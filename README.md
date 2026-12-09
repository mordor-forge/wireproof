# wireproof

Deterministic Rust + Lean 4 framework for building, composing, mutating, formally verifying, and numerically checking typed mathematical and physical system models.

![wireproof live pipeline demo: cross-domain discovery, SVG string-diagram mutation, statement-lock guard, and live Lean 4.36.0 + numeric verification](docs/assets/wireproof-demo.webp)

*36 s walkthrough of [`examples/bio_proofreading_bprg/`](examples/bio_proofreading_bprg/README.md) captured from live `wireproof` + Lean 4.36.0 runs ([download 1080p MP4](docs/assets/wireproof-demo.mp4)).*

## Why `wireproof`

Most model-composition toolkits wrap fragile scripts around a single LLM SDK, hardcoded document parsers, and unchecked generated code. `wireproof` separates deterministic engineering guarantees from pluggable model providers:

- **Verified SI exponent kernel (`wireproof-si`):** Zero-dependency, `no_std` exponent algebra behind `Dimension`, whose scalar kernels carry Anneal contracts proven against their compiled MIR.
- **Typed compositional graph engine (`wireproof-core`):** Represents laws/components as typed maps with explicit input/output ports, physical dimensions, and admissible domain predicates. Ranks candidate connections by interface & domain compatibility before invoking solvers.
- **Statement-locked Lean 4 verification (`wireproof-lean`):** Emits structured Lean 4 modules with cryptographic statement fingerprints so automated proof-repair retries can refine tactic proofs without ever weakening or altering theorem statements.
- **Structural mutation & diff engine (`wireproof-core`):** Applies deterministic graph edits (`add_node`, `remove_node`, `replace_map`, `rewire`, `splice_node`, `update_domain`, `add_claim`, `expose_input`/`expose_output`; declared feedback wires) across one or more merged parents and computes exact parent → child diffs (preserved/added/replaced maps, assumptions, domains, wires, claims).
- **Sandboxed numerical test runner (`wireproof-runner`):** Runs declared pass/fail numerical checks in a fresh temporary directory with a cleared environment, hard wall-clock timeout (process-group kill) and output caps, grades them with a frozen Rust grader, and emits content-addressed (SHA-256) check receipts.
- **Provider-agnostic LLM adapter (`wireproof-llm`):** Clean OpenAI-compatible HTTP client (works with local inference endpoints, proxies, or offline deterministic mocks for CI).
- **Deterministic supervisor & SVG renderer (`wireproof-cli`):** Checkpointed state-machine orchestration (retries & crash recovery only; zero runtime self-modification of verifiers or workflow code) plus zero-dependency SVG string-diagram export.

## Build & Test

```bash
cargo test --workspace                                  # offline, no lean/lake needed
cargo clippy --workspace --all-targets -- -D warnings
cargo fmt --all -- --check
WIREPROOF_LEAN_BIN=/path/to/lean cargo test --workspace -- --ignored   # live Lean 4 tests
```

### Optional: Anneal proof of the SI kernels

`wireproof-si` builds every exponent operation on three scalar kernels (`exp_add`, `exp_sub`, `exp_mul` in `crates/wireproof-si/src/kernel.rs`). Their `anneal::spec` contracts, which compile to nothing, state that every call returns the exact integer result with no panic, abort, wrap or divergence. [Anneal](https://github.com/google/anneal) checks the proof in `crates/wireproof-si/anneal/` against the kernels' compiled MIR. The offline test suite never needs Anneal, Lean, Charon or Aeneas.

```bash
cargo install --locked cargo-anneal@0.2.0-alpha.16
cargo anneal setup                      # downloads its Lean toolchain to ~/.cache/anneal
cargo anneal verify --request crates/wireproof-si/anneal/request.json --artifacts <dir outside the repo>
```

The command must use `--request`: Anneal has no `-p` flag, and it refuses `--manifest-path` for crates that use workspace lints or profiles. After changing a contract, regenerate `anneal/Spec.lean` and its two JSON goldens from the repository root. Use `anneal-spec-lower`, built from `tools/anneal-spec` at the Anneal tag `anneal-v0.2.0-alpha.16`:

```bash
anneal-spec-lower --out-dir crates/wireproof-si/anneal crates/wireproof-si/src/kernel.rs   # --check <dir> verifies freshness
```

## Quick start

```bash
cargo run -q -p wireproof-cli -- doctor
cargo run -q -p wireproof-cli -- run examples/thermal_beam/workflow.toml --mock-lean
```

`wireproof` has 14 subcommands, which together expose every library crate:

- `init`, `doctor`
- `extract`, `register`: turn documents into validated law maps (`wireproof-llm`) and store them in the content-addressed registry
- `validate`, `rank-connections`
- `mutate`, `emit-lean`, `verify`, `repair`: `repair` is the bounded, statement-locked LLM proof-repair loop
- `test-numeric`, `draw`, `bench-faults`
- `run`

`extract` and `repair` work with any OpenAI-compatible endpoint. Here they run against a local one:

```bash
wireproof extract paper.txt --base-url http://127.0.0.1:8080/v1 --model local \
  --out-dir maps/ --registry reg/            # PDFs: add --ingest-cmd pdftotext '{input}' -
wireproof register reg/ child.json --verify  # validate + store; exit 1 on a tampered registry
wireproof rank-connections reg/ --top 10
wireproof repair child.json --out child.lean --trace-out trace.json \
  --base-url http://127.0.0.1:8080/v1 --model local --lean "$(command -v lean)"
```

Exit codes: `0` passed, `1` failing verdict, `2` usage or I/O error. The worked example in [examples/thermal_beam](examples/thermal_beam/README.md) runs through every crate:

1. Two parent graphs are merged and mutated into a coupled child.
2. Ten Lean 4 theorems are proven, statement-locked, with no `sorry`.
3. A sandboxed finite-difference check cross-checks the result.
4. The run is checkpointed and stored in a content-addressed registry.

## Security boundaries

- **Statement lock (`wireproof-lean`):**
  - It hashes every normalized theorem header and every non-proof command.
  - Proofs must be `:= by` tactic blocks indented right of their theorem; any Lean command keyword ends the block.
  - It bans `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`, the compiler's `lc*` axioms, metaprogramming and `#` commands.
  - It rejects string literals containing `{`, because an interpolated string (`s!"…"`, `dbg_trace "…"`) could hide code from the scan.
  - It runs before any verifier. A `#print axioms` audit then allows only `propext`, `Classical.choice` and `Quot.sound`.
- **LLM endpoints (`wireproof-llm`, `extract`, `repair`):**
  - No flag carries an API key. `--api-key-env VAR` names the environment variable to read, so the key never appears in `ps` or shell history. Errors name the variable but never print its value.
  - Extracted maps are validated deterministically before anything is written or registered. An id must be usable as a file name.
  - An `--ingest-cmd` may not put `{input}` in `argv[0]`, so the document can never be run as the program.
  - `repair` checks the statement lock before every verifier call.
- **Sandbox (`wireproof-runner`):** checks get `env_clear()` plus a fixed `PATH`, with `HOME`/`TMPDIR` inside the sandbox. Host secrets never reach them, and anything a check leaves running in its process group is killed when it exits. This isolates the environment and working directory; it is not an OS-level jail.
- **Supervisor (`wireproof-cli`):**
  - It writes only to its run directory, atomically.
  - It retries transient failures within a fixed budget.
  - Check-spec stage files must stay under the spec's directory, and recorded artifacts must be plain files in the run directory.
  - On resume it refuses changed inputs, tampered artifacts or artifact paths, forged verdicts, evidence bound to another Lean source, check spec or composition, and a swapped verifier.
  - A failing verdict is final.

## Documentation

- User & authoring guide (schemas, Lean 4 `Rat` proofs, cross-domain discovery): [docs/GUIDE.md](docs/GUIDE.md)
- Companion agent skill: [skills/wireproof/SKILL.md](skills/wireproof/SKILL.md)
- Worked examples: [examples/thermal_beam](examples/thermal_beam/README.md) · [examples/pdelta_retry_bridge](examples/pdelta_retry_bridge/README.md) · [examples/bio_proofreading_bprg](examples/bio_proofreading_bprg/README.md)
- Engineering specification & acceptance criteria: [docs/SPEC.md](docs/SPEC.md)
- Agent working rules: [AGENTS.md](AGENTS.md)

## Citation & Inspiration

`wireproof` is an independent cleanroom Rust + Lean 4 implementation inspired by **FormalGen** (MIT LAMM Lab; [lamm-mit/FormalGen](https://github.com/lamm-mit/FormalGen)). If you use `wireproof` in research or engineering work, please cite the original FormalGen paper (also recorded in [CITATION.cff](CITATION.cff)):

```bibtex
@misc{marom2026formalgen,
  title         = {FormalGen: Agentic formalization and verification of physical mechanisms for compositional design},
  author        = {Lee Marom and Markus J. Buehler},
  year          = {2026},
  eprint        = {2611.41809},
  archivePrefix = {arXiv},
  primaryClass  = {cs.AI},
  doi           = {10.48550/arXiv.2611.41809},
  url           = {https://arxiv.org/abs/2611.41809}
}
```

## License

Dual-licensed under either of:

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE) or https://www.apache.org/licenses/LICENSE-2.0)
- MIT license ([LICENSE-MIT](LICENSE-MIT) or https://opensource.org/licenses/MIT)

at your option. Unless you explicitly state otherwise, any contribution intentionally submitted for inclusion in this repository, as defined in the Apache-2.0 license, shall be dual licensed as above, without any additional terms or conditions.
