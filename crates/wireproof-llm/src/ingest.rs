//! Document ingestion behind the [`DocumentIngestor`] trait.
//!
//! No extractor is hardcoded: [`PlainTextIngestor`] reads UTF-8 text or
//! Markdown, and [`CommandIngestor`] runs a user-configured argv template
//! (e.g. `["pdftotext", "{input}", "-"]`) in a stripped environment with a hard
//! timeout and an output byte cap.

use std::fs;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use serde::{Deserialize, Serialize};
use wireproof_core::exec::{ExecLimits, run_bounded};
use wireproof_core::{sha256_hex, sha256_hex_reader};

/// Extracted text plus provenance.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DocumentText {
    /// Source path.
    pub source: PathBuf,
    /// SHA-256 of the source file bytes.
    pub source_sha256: String,
    /// Extracted text.
    pub text: String,
    /// Which extractor produced the text.
    pub extractor: String,
}

/// Ingestion failures.
#[derive(Debug, thiserror::Error)]
pub enum IngestError {
    /// Reading the source failed.
    #[error("cannot read {path}: {source}")]
    Io {
        /// Path.
        path: PathBuf,
        /// Cause.
        source: std::io::Error,
    },
    /// The document changed while the extractor was reading it, so the
    /// text cannot be attributed to one source digest.
    #[error("{0} changed during extraction")]
    SourceChanged(PathBuf),
    /// The text is not valid UTF-8.
    #[error("{0} is not valid UTF-8")]
    NotUtf8(PathBuf),
    /// The document or extractor output exceeds the byte cap.
    #[error("{what} exceeds the {limit}-byte cap")]
    TooLarge {
        /// What overflowed.
        what: String,
        /// Cap.
        limit: usize,
    },
    /// The extractor command is misconfigured.
    #[error("invalid extractor command: {0}")]
    BadCommand(String),
    /// The extractor did not finish in time.
    #[error("extractor timed out after {0:?}")]
    Timeout(Duration),
    /// The extractor exited unsuccessfully.
    #[error("extractor failed (exit {code:?}): {stderr}")]
    CommandFailed {
        /// Exit code.
        code: Option<i32>,
        /// Stderr excerpt.
        stderr: String,
    },
}

/// Turns a document into text.
pub trait DocumentIngestor {
    /// Extracts the text of `path`.
    fn extract(&self, path: &Path) -> Result<DocumentText, IngestError>;
}

fn io_error(path: &Path) -> impl Fn(std::io::Error) -> IngestError + '_ {
    move |source| IngestError::Io {
        path: path.to_path_buf(),
        source,
    }
}

/// Reads `path`, refusing it as soon as it is longer than `max_bytes`: nothing
/// past the cap is read or allocated (the source may be a FIFO or a device).
fn read_capped(path: &Path, max_bytes: usize) -> Result<Vec<u8>, IngestError> {
    let file = fs::File::open(path).map_err(io_error(path))?;
    let limit = u64::try_from(max_bytes).unwrap_or(u64::MAX);
    let mut bytes = Vec::new();
    file.take(limit.saturating_add(1))
        .read_to_end(&mut bytes)
        .map_err(io_error(path))?;
    if bytes.len() > max_bytes {
        return Err(IngestError::TooLarge {
            what: path.display().to_string(),
            limit: max_bytes,
        });
    }
    Ok(bytes)
}

/// Streams a regular file through SHA-256.
fn digest_file(path: &Path) -> Result<String, IngestError> {
    let file = fs::File::open(path).map_err(io_error(path))?;
    if !file.metadata().map_err(io_error(path))?.is_file() {
        return Err(io_error(path)(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "not a regular file",
        )));
    }
    sha256_hex_reader(file).map_err(io_error(path))
}

/// Reads UTF-8 text / Markdown files directly.
#[derive(Debug, Clone)]
pub struct PlainTextIngestor {
    /// Maximum accepted file size.
    pub max_bytes: usize,
}

impl Default for PlainTextIngestor {
    fn default() -> Self {
        Self {
            max_bytes: 8 * 1024 * 1024,
        }
    }
}

impl DocumentIngestor for PlainTextIngestor {
    fn extract(&self, path: &Path) -> Result<DocumentText, IngestError> {
        let bytes = read_capped(path, self.max_bytes)?;
        let sha = sha256_hex(&bytes);
        let text =
            String::from_utf8(bytes).map_err(|_| IngestError::NotUtf8(path.to_path_buf()))?;
        Ok(DocumentText {
            source: path.to_path_buf(),
            source_sha256: sha,
            text,
            extractor: "plain-text".into(),
        })
    }
}

/// Runs a configured extraction command. Every `{input}` occurrence in the
/// argv template's arguments is replaced by the document path; the program
/// itself is never taken from the document path.
#[derive(Debug, Clone)]
pub struct CommandIngestor {
    /// Argv template; an argument (not the program) must contain `{input}`.
    pub argv: Vec<String>,
    /// Hard timeout.
    pub timeout: Duration,
    /// Stdout / stderr byte cap.
    pub max_output_bytes: usize,
    /// `PATH` given to the extractor (the rest of the environment is cleared).
    pub path_env: String,
}

impl CommandIngestor {
    /// New ingestor with a 60 s timeout, 16 MiB cap and a minimal `PATH`.
    pub fn new(argv: Vec<String>) -> Self {
        Self {
            argv,
            timeout: Duration::from_secs(60),
            max_output_bytes: 16 * 1024 * 1024,
            path_env: "/usr/local/bin:/usr/bin:/bin".into(),
        }
    }
}

impl DocumentIngestor for CommandIngestor {
    fn extract(&self, path: &Path) -> Result<DocumentText, IngestError> {
        let Some((program, args)) = self.argv.split_first() else {
            return Err(IngestError::BadCommand("argv is empty".into()));
        };
        if program.contains("{input}") {
            return Err(IngestError::BadCommand(
                "argv[0] must not contain `{input}`: the document would be executed".into(),
            ));
        }
        if !args.iter().any(|a| a.contains("{input}")) {
            return Err(IngestError::BadCommand(
                "argv must reference the document with `{input}`".into(),
            ));
        }
        let source_sha256 = digest_file(path)?;
        let input = path.to_string_lossy();
        let mut cmd = Command::new(program);
        cmd.args(args.iter().map(|a| a.replace("{input}", &input)))
            .env_clear()
            .env("PATH", &self.path_env)
            .env("LC_ALL", "C.UTF-8");
        let out = run_bounded(
            &mut cmd,
            &ExecLimits {
                timeout: self.timeout,
                max_output_bytes: self.max_output_bytes,
            },
        )
        .map_err(|e| IngestError::BadCommand(format!("cannot start `{program}`: {e}")))?;
        if out.timed_out {
            return Err(IngestError::Timeout(self.timeout));
        }
        // A stderr overflow kills the extractor too, so stdout may be cut short.
        if out.stdout_truncated || out.stderr_truncated {
            return Err(IngestError::TooLarge {
                what: "extractor output".into(),
                limit: self.max_output_bytes,
            });
        }
        if out.exit_code != Some(0) {
            let stderr = out.stderr_text();
            return Err(IngestError::CommandFailed {
                code: out.exit_code,
                stderr: stderr.chars().take(400).collect(),
            });
        }
        if digest_file(path)? != source_sha256 {
            return Err(IngestError::SourceChanged(path.to_path_buf()));
        }
        let text =
            String::from_utf8(out.stdout).map_err(|_| IngestError::NotUtf8(path.to_path_buf()))?;
        Ok(DocumentText {
            source: path.to_path_buf(),
            source_sha256,
            text,
            extractor: format!("command:{program}"),
        })
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    #[test]
    fn plain_text_reads_utf8_and_hashes_source() {
        let dir = tempfile::tempdir().unwrap();
        let p = dir.path().join("paper.md");
        fs::write(&p, "# Beam\nD = E I\n").unwrap();
        let doc = PlainTextIngestor::default().extract(&p).unwrap();
        assert_eq!(doc.text, "# Beam\nD = E I\n");
        assert_eq!(doc.source_sha256, sha256_hex(b"# Beam\nD = E I\n"));
        fs::write(&p, [0xff, 0xfe]).unwrap();
        assert!(matches!(
            PlainTextIngestor::default().extract(&p),
            Err(IngestError::NotUtf8(_))
        ));
        assert!(matches!(
            PlainTextIngestor { max_bytes: 1 }.extract(&p),
            Err(IngestError::TooLarge { .. })
        ));
    }

    /// A FIFO fed `bytes` by a writer that then holds it open for `hold`.
    fn slow_fifo(dir: &Path, bytes: usize, hold: Duration) -> PathBuf {
        let p = dir.join("fifo");
        let ok = Command::new("mkfifo").arg(&p).status().unwrap().success();
        assert!(ok, "mkfifo failed");
        let w = p.clone();
        std::thread::spawn(move || {
            use std::io::Write as _;
            let mut f = fs::OpenOptions::new().write(true).open(w).unwrap();
            let _ = f.write_all(&vec![b'a'; bytes]);
            std::thread::sleep(hold);
        });
        p
    }

    #[test]
    fn plain_text_stops_reading_at_the_cap() {
        let dir = tempfile::tempdir().unwrap();
        // An endless source: reading it to the end would block for `hold`.
        let fifo = slow_fifo(dir.path(), 4096, Duration::from_secs(10));
        let start = std::time::Instant::now();
        let err = PlainTextIngestor { max_bytes: 1000 }
            .extract(&fifo)
            .unwrap_err();
        assert!(matches!(err, IngestError::TooLarge { .. }), "{err}");
        assert!(
            start.elapsed() < Duration::from_secs(5),
            "read past the cap"
        );
    }

    #[test]
    fn command_ingestor_never_executes_the_document() {
        use std::os::unix::fs::PermissionsExt as _;
        let dir = tempfile::tempdir().unwrap();
        let marker = dir.path().join("executed");
        let p = dir.path().join("doc.sh");
        fs::write(&p, format!("#!/bin/sh\ntouch '{}'\n", marker.display())).unwrap();
        fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
        for argv in [vec!["{input}"], vec!["{input}", "{input}"]] {
            let ing = CommandIngestor::new(argv.iter().map(|a| a.to_string()).collect());
            assert!(matches!(ing.extract(&p), Err(IngestError::BadCommand(_))));
        }
        assert!(!marker.exists(), "the document was run as the extractor");
    }

    #[test]
    fn command_ingestor_rejects_overflowing_stderr() {
        let dir = tempfile::tempdir().unwrap();
        let p = dir.path().join("doc.txt");
        fs::write(&p, "x").unwrap();
        // Exits 0, but stderr overflowed: the cap may have cut the run short.
        let mut ing = CommandIngestor::new(vec![
            "sh".into(),
            "-c".into(),
            "printf '%2000s' '' >&2; echo text".into(),
            "sh".into(),
            "{input}".into(),
        ]);
        ing.max_output_bytes = 1000;
        let err = ing.extract(&p).unwrap_err();
        assert!(matches!(err, IngestError::TooLarge { .. }), "{err}");
    }

    #[test]
    fn command_ingestor_detects_a_document_changed_during_extraction() {
        let dir = tempfile::tempdir().unwrap();
        let p = dir.path().join("doc.txt");
        fs::write(&p, "original").unwrap();
        let ing = CommandIngestor::new(vec![
            "sh".into(),
            "-c".into(),
            "cat \"$1\"; echo swapped > \"$1\"".into(),
            "sh".into(),
            "{input}".into(),
        ]);
        let err = ing.extract(&p).unwrap_err();
        assert!(matches!(err, IngestError::SourceChanged(_)), "{err}");
    }

    #[test]
    fn command_ingestor_runs_template_in_stripped_env() {
        let dir = tempfile::tempdir().unwrap();
        let p = dir.path().join("doc.txt");
        fs::write(&p, "hello").unwrap();
        // `cat {input}` plus a dump of the environment variable names.
        let ing = CommandIngestor::new(vec![
            "sh".into(),
            "-c".into(),
            "cat \"$1\"; echo; env | cut -d= -f1 | sort | tr '\\n' ' '".into(),
            "sh".into(),
            "{input}".into(),
        ]);
        let doc = ing.extract(&p).unwrap();
        assert!(doc.text.starts_with("hello\n"), "{}", doc.text);
        let names: Vec<&str> = doc
            .text
            .lines()
            .nth(1)
            .unwrap()
            .split_whitespace()
            .collect();
        for n in &names {
            assert!(
                ["PATH", "LC_ALL", "PWD", "SHLVL", "_", "OLDPWD"].contains(n),
                "unexpected env var leaked to extractor: {n}"
            );
        }
        assert_eq!(doc.extractor, "command:sh");
    }

    #[test]
    fn command_ingestor_failures() {
        let dir = tempfile::tempdir().unwrap();
        let p = dir.path().join("doc.txt");
        fs::write(&p, "x").unwrap();
        let no_input = CommandIngestor::new(vec!["cat".into()]);
        assert!(matches!(
            no_input.extract(&p),
            Err(IngestError::BadCommand(_))
        ));
        let failing =
            CommandIngestor::new(vec!["sh".into(), "-c".into(), "exit 4 # {input}".into()]);
        assert!(matches!(
            failing.extract(&p),
            Err(IngestError::CommandFailed { code: Some(4), .. })
        ));
        let mut slow =
            CommandIngestor::new(vec!["sh".into(), "-c".into(), "sleep 20 # {input}".into()]);
        slow.timeout = Duration::from_millis(200);
        assert!(matches!(slow.extract(&p), Err(IngestError::Timeout(_))));
        let mut chatty =
            CommandIngestor::new(vec!["sh".into(), "-c".into(), "yes # {input}".into()]);
        chatty.max_output_bytes = 1000;
        assert!(matches!(
            chatty.extract(&p),
            Err(IngestError::TooLarge { .. })
        ));
    }
}
