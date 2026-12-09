# Cross-Domain Worked Example: Non-Markovian Cellular Kinetic Proofreading ↔ Adaptive Execution Resetting (`BPRG`)

This example demonstrates how `wireproof` bridges **2026 cell biology** (non-Markovian kinetic proofreading with stall-fluctuation speed–accuracy reversal: Biswas & Mahadevan, `arXiv:2606.12795v2`, 2026, extending Ravasio et al., *Science* **391**(6787):818–824, 2026) and **distributed systems** (cancellation-based adaptive execution resetting for grey-failure RPCs and LLM/agentic tool calls, coupled to an M/G/1 P-Delta overload gate) via exact SI dimensional typing (`s`, `s^2`, `1/s`, `1`) and `domain_tag` cross-domain filtering.

## The Structural Isomorphism

1. **Parent A (`parents/bio_proofreading_renewal.json` — `cell_biology`):**
   - Two-branch renewal dwell mixture (`T_f` clean/forward vs. `T_s` stalled/mismatched with latent error probability $\mu$), dimensionless groups $(a, p_\mu, \theta_{\mathrm{on}}, CV_s^2, CV_f^2)$, and the exact overhead-coupled speed–accuracy separatrix (Eq. 9 $\iff$ Eq. S20: $CV_{\mathrm{mix}}^2 > 1 + 2\langle T_{\mathrm{on}}\rangle/\langle T_{\mathrm{mix}}\rangle$).
   - Arbitrary-timer error probability $\mu_{ec} = \frac{\mu S_s}{\mu S_s + (1-\mu)S_f}$, mean completion time $\langle T_{ec}\rangle$, clean goodput $G_{ec} = (1-\mu_{ec})/\langle T_{ec}\rangle$, and exact hyper-exponential Laplace observables $(S_f, S_s, E_f, E_s)$ for finite reset rate $k_{ex}$.
2. **Parent B (`parents/cs_execution_reset.json` — `distributed_systems`):**
   - Offered cluster load $\rho_0 = \lambda_{\mathrm{arr}} / \mu_{\mathrm{cap}} \in [0, 0.75]$, open-loop effective utilization $\rho_{\mathrm{eff}}$, P-Delta queueing amplification $\text{DAF} = 1 / (1 - \rho_{\mathrm{eff}}) \in [1, 5]$, and queue-coupled sojourn latency $T_{ec,q}$ / clean goodput $G_{ec,q}$.
3. **Coupled Bridge (`mutation.json` → `child.json`, `bprg_proofreading_bridge`):**
   - Wires Domain A's renewal observables $(E_f, E_s, P_{\mathrm{fin}}, \mu_{ec}, T_{ec})$ into Domain B's cancellation-leak work amplification $A_{\mathrm{work}}$ (`cs_work_amplification`), upgrades `cs_eff_util` to the closed-loop `bprg_pdelta_gate` ($\rho_{\mathrm{eff}} \le \rho_{\mathrm{crit}} = 0.80 \implies \text{DAF} \le 5$), and proves both biological speed–accuracy reversal and distributed-systems subcriticality end-to-end.

## Run End-to-End

```bash
# Offline (mock Lean verifier; statement lock still enforced):
cargo run -q -p wireproof-cli -- run examples/bio_proofreading_bprg/workflow.toml --mock-lean

# With live Lean 4 (via --lean or WIREPROOF_LEAN_BIN):
WIREPROOF_LEAN_BIN=/path/to/lean \
  cargo run -q -p wireproof-cli -- run examples/bio_proofreading_bprg/workflow.toml

# Cross-domain discovery across tagged parent compositions:
TMP=$(mktemp -d)
cargo run -q -p wireproof-cli -- register "$TMP/reg" \
  examples/bio_proofreading_bprg/parents/bio_proofreading_renewal.json \
  examples/bio_proofreading_bprg/parents/cs_execution_reset.json --verify
cargo run -q -p wireproof-cli -- rank-connections "$TMP/reg" --cross-domain-only --top 10
rm -rf "$TMP"
```

## Recorded Outputs

- **Cross-domain connection ranker (`rank-connections <run_dir>/registry --cross-domain-only --top 10`):** `61.7%` pruned (`334` by dimension + `7` by domain → `212` cross-domain feasible pairs), surfacing top `GuaranteedSubset` bridges (`bio_hyperexp_laplace.E_f -> cs_work_amplification.E_f`, `bio_hyperexp_laplace.E_s -> cs_work_amplification.E_s`, `bio_renewal_proofreading.P_fin -> cs_work_amplification.P_fin`, `bio_renewal_proofreading.mu_ec -> cs_coupled_sojourn.mu_ec`) with **9.00×** cross-domain proof-reuse multiplier (`11` certified laws, `88` certified cross-domain chains).
- **Lean 4.36.0 (`bprg_bridge.lean`):** **8/8** statement-locked theorems verified (`0` errors, `0` warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only): `bio_separatrix_poly_equiv`, `bio_strong_stall_reversal`, `bio_general_renewal_error_guard`, `bio_goodput_cancellation_dominance`, `bio_hyperexp_finite_kex_dominance`, `cs_pdelta_margin_pos`, `bridge_load_coupled_subcritical_guard`, and `bridge_inputs_admissible_safe`.
- **Sandboxed numerical check (`check_bprg_renewal.py`, 200,000 renewal + M/M/1 trials):** `21/21` metrics passed (`sep_identity_err = 0`, MC vs analytical `0.12%–0.31%` rel. error, P-Delta `0.088%` rel. error, `3.18×` latency speedup / `3.36×` goodput gain, and overload gate trip `0.8285 -> 0.75`, `DAF = 4.0`).
- **Fault benchmark (`wireproof bench-faults`):** `8/8` faults detected (`100%`), `0%` false positives.

## References

- Arup Biswas and L. Mahadevan (2026). *When proofreading improves both speed and accuracy*. arXiv:2606.12795v2. DOI: `10.48550/arXiv.2606.12795` · https://arxiv.org/abs/2606.12795
- Riccardo Ravasio, Kabir Husain, Constantine G. Evans, Rob Phillips, Marco Ribezzi-Crivellari, Jack W. Szostak, and Arvind Murugan (2026). *Evolution of error correction through a need for speed*. *Science*, **391**(6787):818–824. DOI: `10.1126/science.adt1275`
