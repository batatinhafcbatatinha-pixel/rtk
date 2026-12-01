//! Deduplicates repeated log lines and shows counts instead.

use crate::core::guard::never_worse;
use crate::core::tracking;
use crate::core::truncate::{CAP_WARNINGS, reduced};
use crate::core::utils::truncate;
use anyhow::Result;
use regex::Regex;
use std::collections::HashMap;
use std::fs;
use std::io::{self, BufRead};
use std::path::Path;
use std::sync::LazyLock;

static TIMESTAMP_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"^\d{4}[-/]\d{2}[-/]\d{2}[T ]\d{2}:\d{2}:\d{2}[.,]?\d*\s*").unwrap()
});
static UUID_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}")
        .unwrap()
});
static HEX_RE: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"0x[0-9a-fA-F]+").unwrap());
static NUM_RE: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"\b\d{4,}\b").unwrap());
static PATH_RE: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"/[\w./\-]+").unwrap());
/// Severity words as whole words, so `libSceErrorDialog` or `-Werror` are not errors.
static ERROR_WORD_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(concat!(
        r"(?i)\b(errors?|fatal|panic(ked)?|critical|alert|emerg(ency)?|severe",
        r"|fail(s|ed|ure)?|exception|crash(ed)?|assert(ion)?)\b"
    ))
    .unwrap()
});
static DEC_RE: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"(?:^|\b)\d+\b").unwrap());
static QUOTED_RE: LazyLock<Regex> = LazyLock::new(|| Regex::new(r#"'[^']*'|"[^"]*""#).unwrap());
static OFFSET_RE: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"\+0x[0-9a-fA-F]+").unwrap());
static ANSI_RE: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"\x1b\[[0-9;]*[A-Za-z]").unwrap());
static ISO_TS_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"\d{4}-\d{2}-\d{2}[T ]\d{2}:\d{2}:\d{2}[.,]?\d*Z?").unwrap());
/// Lines that state a build or run failed. They are always shown, all of them, first.
static FAILURE_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(concat!(
        r"(?i)(\berror\s+[A-Z]{1,4}\d{2,5}\b",          // MSVC: error C2065, LNK2019
        r"|:\s*(fatal\s+)?error\s*(\[[^\]]*\])?\s*:",    // gcc/clang/rustc: file:1:2: error:
        r"|(?-i:^\s*error(\[\w+\])?:)",                 // rustc/cargo: error[E0425]: (not "ERROR:" log levels)
        r"|^\s*FAILED:",                                   // ninja
        r"|ninja: build stopped",
        r"|\bmake(\[\d+\])?: \*\*\*",                   // make: *** [x] Error 1
        r"|\bfatal error\b",
        r"|\bunresolved external symbol\b",
        r"|Traceback \(most recent call last\)",
        r"|\bpanicked at\b",
        r"|\bSegmentation fault\b|\bAccess violation\b",
        r"|\bBUILD FAILED\b|\bBuild FAILED\b",
        r"|\bCMake Error\b",                              // CMake Error at x.cmake:12 (message):
        r"|\bunhandled exception\b",                      // crash handlers
        r"|\bdevice (removed|hung|lost)\b|DEVICE_(REMOVED|HUNG)", // GPU device loss
        r"|(?-i:(^|\s)\w*(Error|Exception):\s))"          // KeyError: 'x', RuntimeError: ... (case-sensitive)
    ))
    .unwrap()
});
const MAX_FAILURE_LINES: usize = 60;
const TAIL_LINES: usize = 5;

/// Filter and deduplicate log output
pub fn run_file(file: &Path, verbose: u8) -> Result<()> {
    let timer = tracking::TimedExecution::start();

    if verbose > 0 {
        eprintln!("Analyzing log: {}", file.display());
    }

    let content = fs::read_to_string(file)?;
    let result = analyze_logs(&content);
    let shown = never_worse(&content, &result);
    println!("{}", shown);
    timer.track(&super::read::cat_label(file), "rtk log", &content, shown);
    Ok(())
}

/// Filter logs from stdin
pub fn run_stdin(_verbose: u8) -> Result<()> {
    let timer = tracking::TimedExecution::start();

    let mut content = String::new();
    let stdin = io::stdin();
    for line in stdin.lock().lines() {
        content.push_str(&line?);
        content.push('\n');
    }

    let result = analyze_logs(&content);
    let shown = never_worse(&content, &result);
    println!("{}", shown);

    timer.track("log (stdin)", "rtk log (stdin)", &content, shown);

    Ok(())
}

/// For use by other modules
pub fn run_stdin_str(content: &str) -> String {
    analyze_logs(content)
}

fn analyze_logs(content: &str) -> String {
    let mut result = Vec::new();
    let mut error_counts: HashMap<String, usize> = HashMap::new();
    let mut warn_counts: HashMap<String, usize> = HashMap::new();
    let mut info_counts: HashMap<String, usize> = HashMap::new();
    let mut unique_errors: Vec<String> = Vec::new();
    let mut unique_warnings: Vec<String> = Vec::new();
    let mut unclassified_count = 0;
    let mut examples = Vec::new();
    let mut failure_counts: HashMap<String, usize> = HashMap::new();
    let mut unique_failures: Vec<String> = Vec::new();
    // Leave room for error and warning details when the log is mostly routine output.
    const MAX_OTHER_EXAMPLES: usize = reduced(CAP_WARNINGS, 7);

    // Use module-level LazyLock regexes for normalization

    for line in content.lines() {
        let line_lower = line.to_lowercase();

        // Normalize for deduplication
        let normalized =
            normalize_log_line(line, &TIMESTAMP_RE, &UUID_RE, &HEX_RE, &NUM_RE, &PATH_RE);

        // Categorize. The error bucket also covers severity labels above ERROR
        // (CRITICAL, FATAL, ALERT, EMERGENCY, SEVERE, PANIC) — these are the most
        // important lines in a log and were previously dropped as noise when they
        // didn't literally contain "error".
        if FAILURE_RE.is_match(line) {
            let count = failure_counts.entry(failure_key(line)).or_insert(0);
            if *count == 0 {
                unique_failures.push(line.to_string());
            }
            *count += 1;
        }
        if ERROR_WORD_RE.is_match(line) {
            let count = error_counts.entry(normalized.clone()).or_insert(0);
            // A failure line is already printed whole under [FAILURES]; count it, list it once.
            if *count == 0 && !FAILURE_RE.is_match(line) {
                unique_errors.push(line.to_string());
            }
            *count += 1;
        } else if line_lower.contains("warn") || line_lower.contains("notice") {
            let count = warn_counts.entry(normalized.clone()).or_insert(0);
            if *count == 0 {
                unique_warnings.push(line.to_string());
            }
            *count += 1;
        } else if line_lower.contains("info") {
            *info_counts.entry(normalized).or_insert(0) += 1;
        } else if !line.trim().is_empty() {
            unclassified_count += 1;
            if examples.len() < MAX_OTHER_EXAMPLES && !examples.contains(&line) {
                examples.push(line);
            }
        }
    }

    // Summary
    let total_errors: usize = error_counts.values().sum();
    let total_warnings: usize = warn_counts.values().sum();
    let total_info: usize = info_counts.values().sum();

    result.push("Log Summary".to_string());
    result.push(format!(
        "   [error] {} errors ({} unique)",
        total_errors,
        error_counts.len()
    ));
    result.push(format!(
        "   [warn] {} warnings ({} unique)",
        total_warnings,
        warn_counts.len()
    ));
    result.push(format!("   [info] {} info messages", total_info));
    if unclassified_count > 0 {
        let unit = if unclassified_count == 1 {
            "line"
        } else {
            "lines"
        };
        result.push(format!(
            "   [other] {unclassified_count} unclassified {unit}"
        ));
        for line in examples {
            result.push(format!("      {}", truncate(line, 100)));
        }
    }
    result.push(String::new());

    // Failures, errors and warnings: similar messages collapse into one family (first one shown,
    // with its total count and variant count), in order of first appearance, so a rare line is
    // never pushed out by a frequent one. Families past the cap stay recoverable via the hint.
    render_bucket(&mut result, "[FAILURES]", &unique_failures, &failure_counts, MAX_FAILURE_LINES, "log_failures", 300, true);
    render_bucket(&mut result, "[ERRORS]", &unique_errors, &error_counts, 40, "log_errors", 160, false);
    render_bucket(&mut result, "[WARNINGS]", &unique_warnings, &warn_counts, 15, "log_warnings", 160, false);

    let tail: Vec<&str> = content.lines().filter(|l| !l.trim().is_empty()).collect();
    if !tail.is_empty() {
        result.push(String::new());
        result.push("[TAIL]".to_string());
        for l in &tail[tail.len().saturating_sub(TAIL_LINES)..] {
            result.push(format!("   {}", truncate(l, 400)));
        }
    }

    result.join("\n")
}

fn failure_key(line: &str) -> String {
    let plain = ANSI_RE.replace_all(line, "");
    let plain = ISO_TS_RE.replace_all(&plain, "");
    let plain = TIMESTAMP_RE.replace_all(&plain, "");
    OFFSET_RE.replace_all(plain.trim(), "+OFF").to_string()
}

fn render_bucket(
    result: &mut Vec<String>,
    title: &str,
    uniques: &[String],
    counts: &HashMap<String, usize>,
    cap: usize,
    slug: &str,
    max_len: usize,
    strict: bool,
) {
    if uniques.is_empty() {
        return;
    }
    let mut order: Vec<String> = Vec::new();
    let mut fams: HashMap<String, (usize, usize, usize)> = HashMap::new(); // key -> (first idx, total, variants)
    for (i, u) in uniques.iter().enumerate() {
        // Strict buckets (failures) count and group by the line itself with only colour codes,
        // timestamps and +0x offsets folded: two compile errors on different lines or names stay
        // apart, the same crash at different addresses folds into one.
        let key = if strict {
            failure_key(u)
        } else {
            // Family key: the whole message with only the parts that vary between repeats folded
            // (colour codes, timestamps, quoted names, +0x offsets, decimal numbers). Hex status
            // and exception codes are kept, they tell failures apart.
            let plain = ANSI_RE.replace_all(u, "");
            let plain = ISO_TS_RE.replace_all(&plain, "");
            let plain = TIMESTAMP_RE.replace_all(&plain, "");
            let plain = QUOTED_RE.replace_all(&plain, "'Q'");
            let plain = OFFSET_RE.replace_all(&plain, "+OFF");
            DEC_RE.replace_all(plain.trim(), "#").to_string()
        };
        let n = if strict {
            failure_key(u)
        } else {
            normalize_log_line(u, &TIMESTAMP_RE, &UUID_RE, &HEX_RE, &NUM_RE, &PATH_RE)
        };
        let c = *counts.get(&n).unwrap_or(&1);
        match fams.get_mut(&key) {
            Some(f) => {
                f.1 += c;
                f.2 += 1;
            }
            None => {
                fams.insert(key.clone(), (i, c, 1));
                order.push(key);
            }
        }
    }
    result.push(title.to_string());
    for key in order.iter().take(cap) {
        let (i, total, variants) = fams[key];
        let line = ANSI_RE.replace_all(&uniques[i], "").to_string();
        let mut s = String::from("   ");
        if total > 1 {
            s.push_str(&format!("[×{}] ", total));
        }
        s.push_str(&truncate(&line, max_len));
        if variants > 1 {
            s.push_str(&format!("  (+{} variants)", variants - 1));
        }
        result.push(s);
    }
    if order.len() > cap {
        let hidden: Vec<&str> = order[cap..].iter().map(|k| uniques[fams[k].0].as_str()).collect();
        let hint = crate::core::tee::force_tee_tail_hint(&hidden.join("\n"), slug, 1)
            .map(|h| format!(" {}", h))
            .unwrap_or_default();
        result.push(format!("   ... +{} more{}", order.len() - cap, hint));
    }
    result.push(String::new());
}

fn normalize_log_line(
    line: &str,
    timestamp_re: &Regex,
    uuid_re: &Regex,
    hex_re: &Regex,
    num_re: &Regex,
    path_re: &Regex,
) -> String {
    let plain = ANSI_RE.replace_all(line, "");
    let plain = ISO_TS_RE.replace_all(&plain, "");
    let mut normalized = timestamp_re.replace_all(&plain, "").to_string();
    normalized = uuid_re.replace_all(&normalized, "<UUID>").to_string();
    normalized = hex_re.replace_all(&normalized, "<HEX>").to_string();
    normalized = num_re.replace_all(&normalized, "<NUM>").to_string();
    normalized = path_re.replace_all(&normalized, "<PATH>").to_string();
    normalized.trim().to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unclassified_lines_are_counted_with_distinct_bounded_examples() {
        let mut log = String::new();
        for id in 1..=40 {
            log.push_str(&format!("api-log-line\nrequest served id={id}\n"));
        }
        let result = run_stdin_str(&log);
        assert!(
            // The log now ends with its [TAIL] block, so the summary is checked in place.
            result.contains(concat!(
                "   [other] 80 unclassified lines\n",
                "      api-log-line\n",
                "      request served id=1\n",
                "      request served id=2\n",
            )),
            "{result}"
        );
        assert!(result.len() < log.len());
    }

    #[test]
    fn unclassified_examples_are_truncated_only_past_100_characters() {
        let at_limit = "é".repeat(100);
        let over_limit = "界".repeat(101);
        let result = run_stdin_str(&format!("{at_limit}\n{over_limit}\n"));
        let expected = format!("      {at_limit}\n      {}...\n", "界".repeat(97));
        assert!(result.contains(&expected), "{result}");
    }

    #[test]
    fn unclassified_lines_in_mixed_logs_exclude_blank_lines() {
        let result = run_stdin_str("INFO ready\nWARN retry\nERROR timeout\n\n  \nworker stopped\n");
        assert!(result.contains("1 info messages"));
        assert!(result.contains("1 warnings"));
        assert!(result.contains("1 errors"));
        assert!(
            result.contains("   [other] 1 unclassified line\n      worker stopped\n"),
            "{result}"
        );
        assert!(!run_stdin_str(" \nINFO ready\n").contains("unclassified"));
    }

    #[test]
    fn test_analyze_logs() {
        let logs = r#"
2024-01-01 10:00:00 ERROR: Connection failed to /api/server
2024-01-01 10:00:01 ERROR: Connection failed to /api/server
2024-01-01 10:00:02 ERROR: Connection failed to /api/server
2024-01-01 10:00:03 WARN: Retrying connection
2024-01-01 10:00:04 INFO: Connected
"#;
        let result = analyze_logs(logs);
        assert!(result.contains("×3"));
        assert!(result.contains("ERRORS"));
    }

    #[test]
    fn test_analyze_logs_extended_severity_keywords() {
        let logs = "2024-01-01 10:00:00 CRITICAL: disk full\n\
                    2024-01-01 10:00:01 ALERT: memory pressure\n\
                    2024-01-01 10:00:02 emerg: system shutdown imminent\n\
                    2024-01-01 10:00:03 SEVERE: data corruption detected\n\
                    2024-01-01 10:00:04 notice: config reloaded\n";
        let result = analyze_logs(logs);
        assert!(
            result.contains("ERRORS"),
            "critical/alert/emerg/severe should count as errors"
        );
        assert!(
            result.contains("WARNINGS"),
            "notice should count as warning"
        );
    }

    #[test]
    fn build_failure_is_never_hidden_by_noisy_error_words() {
        let mut log = String::new();
        for i in 0..40 {
            log.push_str(&format!("[{i}/99] Building CXX object libs/libSceErrorDialog/src/Err{i}.cpp.obj\n"));
            log.push_str(&format!("[{i}/99] Patching NIDs for libSceErrorDialog{i}\n"));
        }
        log.push_str("D:\\src\\GraphicsRender.cpp(4821,17): error C2065: 'x': undeclared identifier\n");
        log.push_str("FAILED: emulator.dir/src/GraphicsRender.cpp.obj\n");
        for i in 0..40 {
            log.push_str(&format!("[{i}/99] Building CXX object more/File{i}.cpp.obj\n"));
        }
        log.push_str("ninja: build stopped: subcommand failed.\n");
        let result = analyze_logs(&log);
        assert!(result.contains("error C2065: 'x': undeclared identifier"), "{result}");
        assert!(result.contains("FAILED: emulator.dir/src/GraphicsRender.cpp.obj"), "{result}");
        assert!(result.contains("ninja: build stopped"), "{result}");
        let errors = result.split("[ERRORS]").nth(1).unwrap_or("");
        assert!(!errors.contains("libSceErrorDialog"), "{result}");
        assert_eq!(result.matches("error C2065").count(), 1, "{result}");
    }

    #[test]
    fn rare_failure_is_not_folded_into_a_frequent_one() {
        let mut log = String::new();
        for i in 0..120 {
            log.push_str(&format!("app: unhandled exception 0x80000003 at core.dll+0x1ce{i:03x}\n"));
            log.push_str(&format!("INFO step {i}\n"));
        }
        log.push_str("app: unhandled exception 0xc0000005 at core.dll+0x2215c35 (write 0x0)\n");
        for i in 0..50 {
            log.push_str(&format!("WARN shader {i} compile failed, retrying\n"));
        }
        let result = analyze_logs(&log);
        assert!(result.contains("0xc0000005 at core.dll+0x2215c35"), "{result}");
        assert!(result.contains("variants"), "{result}");
    }

    #[test]
    fn distinct_compile_errors_in_one_file_are_all_listed() {
        let mut log = String::new();
        for i in 0..30 {
            log.push_str(&format!("[{i}/99] Building CXX object a/File{i}.cpp.obj\n"));
        }
        log.push_str("D:\\src\\Render.cpp(4821,17): error C2065: 'alpha': undeclared identifier\n");
        log.push_str("D:\\src\\Render.cpp(4822,9): error C2065: 'beta': undeclared identifier\n");
        log.push_str("D:\\src\\Render.cpp(5010,3): error C2039: 'flush': is not a member of 'Device'\n");
        let result = analyze_logs(&log);
        assert!(result.contains("(4821,17): error C2065: 'alpha'"), "{result}");
        assert!(result.contains("(4822,9): error C2065: 'beta'"), "{result}");
        assert!(result.contains("(5010,3): error C2039"), "{result}");
    }

    #[test]
    fn log_tail_is_always_kept() {
        let mut log = String::new();
        for i in 0..200 {
            log.push_str(&format!("INFO step {i}\n"));
        }
        log.push_str("last thing the program said\n");
        let result = analyze_logs(&log);
        assert!(result.contains("[TAIL]") && result.contains("last thing the program said"), "{result}");
    }

    #[test]
    fn test_analyze_logs_multibyte() {
        let logs = format!(
            "2024-01-01 10:00:00 ERROR: {} connection failed\n\
             2024-01-01 10:00:01 WARN: {} retry attempt\n",
            "ข้อผิดพลาด".repeat(15),
            "คำเตือน".repeat(15)
        );
        let result = analyze_logs(&logs);
        // Should not panic even with very long multi-byte messages
        assert!(result.contains("ERRORS"));
    }
}
