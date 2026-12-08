//! Error type shared by the deterministic core.

use std::path::PathBuf;

use crate::dimension::DimensionError;
use crate::domain::DomainError;

/// Errors produced by `wireproof-core`.
#[derive(Debug, thiserror::Error)]
pub enum CoreError {
    /// A value could not be converted to (or from) canonical JSON.
    #[error("serialization failed: {0}")]
    Serialization(String),
    /// Dimensional algebra failed (overflow or custom-dimension misuse).
    #[error(transparent)]
    Dimension(#[from] DimensionError),
    /// A domain bound is malformed (NaN, infinite, inverted or empty).
    #[error(transparent)]
    Domain(#[from] DomainError),
    /// A structural mutation could not be applied.
    #[error("mutation rejected: {0}")]
    Mutation(String),
    /// Filesystem error, with the path that triggered it.
    #[error("I/O error at {path}: {source}")]
    Io {
        /// Path being read or written.
        path: PathBuf,
        /// Underlying I/O error.
        source: std::io::Error,
    },
    /// A stored registry object failed digest verification or is malformed.
    #[error("registry integrity violation: {0}")]
    Integrity(String),
    /// A requested object does not exist.
    #[error("not found: {0}")]
    NotFound(String),
}

impl CoreError {
    /// Helper to wrap an [`std::io::Error`] together with the offending path.
    pub fn io(path: impl Into<PathBuf>, source: std::io::Error) -> Self {
        Self::Io {
            path: path.into(),
            source,
        }
    }
}
