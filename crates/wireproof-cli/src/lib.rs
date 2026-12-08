//! # wireproof-cli
//!
//! The `wireproof` command line:
//!
//! * [`commands`]: the thirteen subcommands, writing to any [`std::io::Write`];
//! * [`pipeline`]: the checkpointed, non-self-modifying workflow state
//!   machine behind `wireproof run`;
//! * [`workflow`]: the `workflow.toml` format;
//! * [`io`]: JSON helpers and atomic writes.

pub mod commands;
pub mod io;
pub mod pipeline;
pub mod workflow;

/// CLI-level failures.
#[derive(Debug, thiserror::Error)]
pub enum CliError {
    /// Bad arguments, configuration or input documents.
    #[error("{0}")]
    Usage(String),
    /// File-system failure.
    #[error("{0}")]
    Io(String),
}

/// Result of a subcommand: `Ok(true)` passed, `Ok(false)` produced a failing
/// verdict (exit code 1), `Err` could not run (exit code 2).
pub type Outcome = Result<bool, CliError>;
