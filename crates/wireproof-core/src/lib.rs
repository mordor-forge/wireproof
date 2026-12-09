//! # wireproof-core
//!
//! Deterministic core of `wireproof`: physical dimensions, admissible domains,
//! typed law-map compositions and their static validator, the interface/domain
//! compatibility ranker, structural mutations with exact diffs, the
//! fault-injection benchmark, the SVG string-diagram renderer and the
//! content-addressed registry.
//!
//! Nothing in this crate talks to the network, an LLM or a proof assistant.
//! Every output is a pure function of its inputs (wall-clock timestamps are only
//! produced by [`time::utc_now_rfc3339`] when callers explicitly ask for one).

pub mod canonical;
pub mod compat;
pub mod diagram;
pub mod dimension;
pub mod domain;
pub mod error;
pub mod exec;
pub mod fault_bench;
pub mod graph;
pub mod mutation;
pub mod receipts;
pub mod registry;
pub mod time;

pub use canonical::{content_digest, sha256_hex, sha256_hex_reader, to_canonical_json};
pub use compat::{
    CompatibilityReport, ConnectionCandidate, ProofReuseClosure, RankOptions, rank_connections,
    rank_connections_with_options,
};
pub use diagram::render_svg;
pub use dimension::{Dimension, DimensionError};
pub use domain::{DomainBound, DomainCompat, DomainError};
pub use error::CoreError;
pub use fault_bench::{FaultBenchReport, FaultKind, run_fault_benchmark};
pub use graph::{
    Assumption, Claim, Composition, FeedbackSpec, IssueCode, LawMap, NodeInstance, Port, PortRef,
    Severity, SourceRef, ValidationIssue, ValidationReport, Wire, validate_composition,
    validate_law_map,
};
pub use mutation::{MutationDiff, MutationOp, MutationPlan, apply_mutation, apply_plan};
pub use receipts::{
    DiagnosticSeverity, LeanDiagnostic, MetricResult, NumericCheckReceipt, ProofCertificate,
};
pub use registry::{IndexEntry, ObjectKind, Registry, RegistryObject};
