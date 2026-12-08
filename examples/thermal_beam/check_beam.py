#!/usr/bin/env python3
"""Discrete check of the thermally stiffened cantilever (stdlib only).

Marches the Euler-Bernoulli equation w''(x) = M(x) / D with M(x) = F (L - x)
and w(0) = w'(0) = 0 using second-order central differences, for the
reference rigidity D0 = E I and for D_eff = D0 (1 + k alpha dT). Prints one
JSON object {"metrics": {...}} that wireproof grades against the frozen
expectations in check_spec.json.
"""

import json
import sys

# Admissible boundary inputs of `thermal_stiffened_beam` (SI units).
E = 200e9  # Pa, structural steel
B, H = 0.05, 0.10  # m, rectangular section
I = B * H**3 / 12.0  # m^4
F = 1000.0  # N, tip load
L = 2.0  # m
ALPHA = 1.2e-5  # 1/K
DT = 150.0  # K
K = 25.0  # stiffening sensitivity (dimensionless)
N = 2000  # grid intervals


def admissible():
    return (
        E > 0
        and I > 0
        and F >= 0
        and 0.1 <= L <= 10
        and 0 < ALPHA <= 5e-5
        and 0 <= DT <= 400
        and 0 <= K <= 50
    )


def tip_deflection_fd(d, n=N):
    """Central-difference march; the start uses w(h) ~ h^2/2 w''(0)."""
    h = L / n
    w_prev, w = 0.0, 0.5 * h * h * F * L / d
    for i in range(1, n):
        x = i * h
        w_prev, w = w, 2.0 * w - w_prev + h * h * F * (L - x) / d
    return w


def main():
    if not admissible():
        print("inputs outside the composition's admissible domain", file=sys.stderr)
        return 2
    eps_th = ALPHA * DT
    d0 = E * I
    d_eff = d0 * (1.0 + K * eps_th)
    ratio_analytic = d_eff / d0
    delta_analytic = F * L**3 / (3.0 * d_eff)
    delta_fd_0 = tip_deflection_fd(d0)
    delta_fd_eff = tip_deflection_fd(d_eff)
    ratio_fd = delta_fd_0 / delta_fd_eff  # stiffness ~ 1 / deflection
    metrics = {
        "thermal_strain": eps_th,
        "stiffness_ratio_analytic": ratio_analytic,
        "stiffness_ratio_fd": ratio_fd,
        "stiffness_ratio_rel_error": abs(ratio_fd - ratio_analytic) / ratio_analytic,
        "tip_deflection_m": delta_fd_eff,
        "tip_deflection_rel_error": abs(delta_fd_eff - delta_analytic) / delta_analytic,
    }
    print(json.dumps({"metrics": metrics}, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
