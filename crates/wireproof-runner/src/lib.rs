//! # wireproof-runner
//!
//! Sandboxed numeric checks with frozen pass criteria:
//!
//! * [`spec`]: [`NumericCheckSpec`] / [`MetricExpectation`], validated and
//!   content-addressed (receipts bind to the spec digest);
//! * [`grader`]: the deterministic Rust grader (rejects `NaN`, `Inf`,
//!   missing or non-numeric metrics and out-of-tolerance values);
//! * [`sandbox`]: [`SubprocessRunner`] (temporary working directory, cleared
//!   environment, hard timeout with process-group kill, output caps) and an
//!   offline [`MockRunner`].

pub mod grader;
pub mod sandbox;
pub mod spec;

pub use grader::{ObservedValue, grade, grade_metric, parse_metrics};
pub use sandbox::{
    MockRunner, NumericRun, NumericRunner, RunnerError, SAFE_PATH, SANDBOX_ENV_KEYS,
    SubprocessRunner,
};
pub use spec::{MetricExpectation, NumericCheckSpec};
