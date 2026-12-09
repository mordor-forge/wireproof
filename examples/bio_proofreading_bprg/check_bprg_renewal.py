#!/usr/bin/env python3
"""Deterministic numerical verification of BPRG (Biswas-Mahadevan renewal + P-Delta coupling).

Verifies:
1. Exact Biswas-Mahadevan (2026) Eq. 9 == Eq. S20 separatrix identity and hyper-exponential
   speed + accuracy + goodput reversal (analytical rational values vs 200,000-trial renewal MC).
2. Fast-fail error inversion (S_s > S_f => mu_ec > mu), verifying Gate 1 necessity.
3. Prompt-cancellation work contraction (A_work < 1 at gamma_leak = 0) and closed-loop
   BPRG P-Delta load gate (rho_eff <= 0.80, DAF <= 5.0) vs discrete-event M/M/1/renewal queue.
"""
from fractions import Fraction
import json
import math
import random


def sim_hyperexp_renewal(rng, n_requests, mu, w1, k_s1, k_s2, k_f, k_ex, t_on, gamma_leak):
    """Simulate i.i.d. renewal proofreading attempts until completion."""
    total_time = 0.0
    total_work = 0.0
    errors = 0
    attempts = 0
    completions = 0

    for _ in range(n_requests):
        req_time = 0.0
        while True:
            attempts += 1
            is_err = rng.random() < mu
            if is_err:
                rate = k_s1 if rng.random() < w1 else k_s2
            else:
                rate = k_f
            t_dwell = -math.log(rng.random()) / rate
            t_ex = -math.log(rng.random()) / k_ex
            if t_dwell < t_ex:
                req_time += t_on + t_dwell
                total_work += t_dwell
                completions += 1
                if is_err:
                    errors += 1
                break
            else:
                req_time += t_on + t_ex
                total_work += t_ex + gamma_leak * (t_dwell - t_ex)
        total_time += req_time

    mu_ec = errors / n_requests
    t_ec = total_time / n_requests
    g_ec = (1.0 - mu_ec) / t_ec
    p_fin = completions / attempts
    return mu_ec, t_ec, g_ec, p_fin, total_work / n_requests


def sim_mm1_effective(rng, rho_eff, w_attempt, n_warmup=20_000, n_samples=200_000):
    """Discrete-event M/M/1 queue driven at effective utilization rho_eff."""
    mu_cap = 1.0 / w_attempt
    lam_eff = rho_eff * mu_cap
    t_arr = 0.0
    t_free = 0.0
    sojourn_sum = 0.0
    for i in range(n_warmup + n_samples):
        t_arr += -math.log(rng.random()) / lam_eff
        start = t_arr if t_arr > t_free else t_free
        svc = -math.log(rng.random()) / mu_cap
        t_free = start + svc
        if i >= n_warmup:
            sojourn_sum += (t_free - t_arr)
    mean_sojourn = sojourn_sum / n_samples
    daf_sim = mean_sojourn / w_attempt
    return daf_sim, mean_sojourn


def main():
    rng = random.Random(42)

    # 1. Exact Biswas-Mahadevan (2026) hyper-exponential benchmark witness (Claim 1 & Claim 5)
    mu_q = Fraction(3, 5)
    t_on_q = Fraction(1, 100)
    k_f_q = Fraction(10, 1)
    w1_q = Fraction(9, 10)
    k_s1_q = Fraction(10, 1)
    k_s2_q = Fraction(1, 10)
    k_ex_q = Fraction(1, 2)

    t_f_q = Fraction(1, 1) / k_f_q
    t_s_q = w1_q / k_s1_q + (1 - w1_q) / k_s2_q
    t_f2_q = Fraction(2, 1) / (k_f_q * k_f_q)
    t_s2_q = 2 * w1_q / (k_s1_q * k_s1_q) + 2 * (1 - w1_q) / (k_s2_q * k_s2_q)

    t_mix_q = mu_q * t_s_q + (1 - mu_q) * t_f_q
    t_mix2_q = mu_q * t_s2_q + (1 - mu_q) * t_f2_q
    cv_mix2_q = (t_mix2_q - t_mix_q * t_mix_q) / (t_mix_q * t_mix_q)
    delta_sep_q = cv_mix2_q - (1 + 2 * t_on_q / t_mix_q)

    a_q = t_f_q / t_s_q
    p_mu_q = (1 - mu_q) / mu_q
    theta_on_q = t_on_q / t_s_q
    cv_s2_q = (t_s2_q - t_s_q * t_s_q) / (t_s_q * t_s_q)
    cv_f2_q = (t_f2_q - t_f_q * t_f_q) / (t_f_q * t_f_q)
    delta_eq9_q = (cv_s2_q + a_q * a_q * p_mu_q * cv_f2_q) - (
        2 * theta_on_q * (1 + a_q * p_mu_q)
        + Fraction(2, 1) / (1 + p_mu_q) * (1 + a_q * p_mu_q) * (1 + a_q * p_mu_q)
        - a_q * a_q * p_mu_q
        - 1
    )
    sep_identity_err = abs(float(mu_q * t_s_q * t_s_q * delta_eq9_q - t_mix_q * t_mix_q * delta_sep_q))

    s_s_q = w1_q * k_s1_q / (k_s1_q + k_ex_q) + (1 - w1_q) * k_s2_q / (k_s2_q + k_ex_q)
    s_f_q = k_f_q / (k_f_q + k_ex_q)
    e_s_q = w1_q / (k_s1_q + k_ex_q) + (1 - w1_q) / (k_s2_q + k_ex_q)
    e_f_q = Fraction(1, 1) / (k_f_q + k_ex_q)
    p_fin_q = mu_q * s_s_q + (1 - mu_q) * s_f_q
    mu_ec_q = (mu_q * s_s_q) / p_fin_q
    t_ec_q = (t_on_q + mu_q * e_s_q + (1 - mu_q) * e_f_q) / p_fin_q
    g_ec_q = (1 - mu_ec_q) / t_ec_q
    t_0_q = t_on_q + t_mix_q
    g_0_q = (1 - mu_q) / t_0_q

    # Monte Carlo validation (200,000 requests)
    mu_ec_mc, t_ec_mc, g_ec_mc, p_fin_mc, mean_work_mc = sim_hyperexp_renewal(
        rng, 200_000, float(mu_q), float(w1_q), float(k_s1_q), float(k_s2_q),
        float(k_f_q), float(k_ex_q), float(t_on_q), gamma_leak=0.0
    )

    mu_ec_rel_err = abs(mu_ec_mc - float(mu_ec_q)) / float(mu_ec_q)
    t_ec_rel_err = abs(t_ec_mc - float(t_ec_q)) / float(t_ec_q)
    g_ec_rel_err = abs(g_ec_mc - float(g_ec_q)) / float(g_ec_q)

    # 2. Fast-fail error inversion regime (S_s > S_f => mu_ec > mu)
    inv_mu = 0.30
    inv_mu_ec_mc, _, _, _, _ = sim_hyperexp_renewal(
        rng, 50_000, inv_mu, 0.5, 10.0, 10.0, 1.0, 1.0, 0.01, gamma_leak=0.0
    )
    inversion_delta = inv_mu_ec_mc - inv_mu

    # 3. Coupled P-Delta queue verification under prompt cancellation (gamma_leak = 0)
    a_work_prompt_q = (
        (1 - mu_q) * e_f_q + mu_q * e_s_q
    ) / (p_fin_q * t_mix_q)
    a_work_prompt_mc = mean_work_mc / float(t_mix_q)

    rho_0 = 0.60
    rho_crit = 0.80
    rho_eff_prompt = rho_0 * float(a_work_prompt_q)
    daf_analytic = 1.0 / (1.0 - rho_eff_prompt)
    daf_sim, t_ec_q_sim = sim_mm1_effective(rng, rho_eff_prompt, float(t_ec_q))
    daf_rel_err = abs(daf_sim - daf_analytic) / daf_analytic

    # High-leak P-Delta gate check: gamma_leak = 1.0 at rho_0 = 0.75 trips rho_crit = 0.80
    # and falls back cleanly to rho_0 = 0.75 (DAF = 4.0 <= 5.0).
    a_work_trip_q = Fraction(1, 1) / p_fin_q
    rho_0_hi = 0.75
    raw_rho_eff_trip = rho_0_hi * float(a_work_trip_q)
    gated_rho_eff_trip = raw_rho_eff_trip if raw_rho_eff_trip <= rho_crit else rho_0_hi
    gated_daf_trip = 1.0 / (1.0 - gated_rho_eff_trip)

    print(json.dumps({
        "metrics": {
            "sep_identity_err": sep_identity_err,
            "delta_sep": float(delta_sep_q),
            "mu_ec_analytic": float(mu_ec_q),
            "mu_ec_mc": mu_ec_mc,
            "mu_ec_rel_err": mu_ec_rel_err,
            "t_ec_analytic": float(t_ec_q),
            "t_ec_mc": t_ec_mc,
            "t_ec_rel_err": t_ec_rel_err,
            "speedup_ratio": float(t_0_q) / t_ec_mc,
            "goodput_gain_ratio": g_ec_mc / float(g_0_q),
            "g_ec_rel_err": g_ec_rel_err,
            "inversion_mu_delta": inversion_delta,
            "a_work_prompt": float(a_work_prompt_q),
            "a_work_prompt_mc_err": abs(a_work_prompt_mc - float(a_work_prompt_q)) / float(a_work_prompt_q),
            "rho_eff_prompt": rho_eff_prompt,
            "daf_analytic": daf_analytic,
            "daf_sim": daf_sim,
            "daf_rel_err": daf_rel_err,
            "raw_rho_eff_trip": raw_rho_eff_trip,
            "gated_rho_eff_trip": gated_rho_eff_trip,
            "gated_daf_trip": gated_daf_trip,
        }
    }))


if __name__ == "__main__":
    main()
