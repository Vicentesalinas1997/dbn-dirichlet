#!/usr/bin/env python3
"""Arb interval verification of regions (b) and (c) for a selected (m,d).

Run 03_export_gp_config.py first. This check is independent of the GP meshes
for region (a); if a region-(a) certificate is present, a combined report is
also written. All inequalities here are recomputed with Arb.
"""

from __future__ import annotations

import csv
import importlib
import json
import math
import os
from fractions import Fraction
from pathlib import Path

from flint import arb, ctx

ARB_PRECISION_BITS = 128
ctx.prec = ARB_PRECISION_BITS

HERE = Path(__file__).resolve().parent
OUT = Path(os.environ.get("POLYMATH_OUTPUT", HERE / "output"))
CONFIG_PATH = Path(os.environ.get("POLYMATH_CONFIG", OUT / "selected_candidate.json"))
if not CONFIG_PATH.exists():
    raise SystemExit("Run 03_export_gp_config.py first.")
CONFIG = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
M = int(CONFIG["m"])
D_CHAR = int(CONFIG["d"])
T_TEXT = str(CONFIG["t0"])
Y_TEXT = str(CONFIG["y0"])
X_TEXT = str(CONFIG["X"])
D_CAP_TEXT = str(CONFIG.get("D_cap", "1"))
D_CAP = arb(D_CAP_TEXT)
# Certify the larger rectangle [X,X1] x [y0,D_CAP], which contains the
# smaller region required by the zero-free criterion and matches the full
# left-edge evaluation used below.
Y_CERT = D_CAP
M1 = int(CONFIG["M1"])
TAG = f"m{M}_d{D_CHAR}"
CERT_DIR = OUT / f"arb_certification_{TAG}"
BASE_REPORT = CERT_DIR / f"certificate_{TAG}.json"
FULL_LEFT_REPORT = CERT_DIR / f"left_edge_full_{TAG}.json"
REPORT_PATH = CERT_DIR / f"regions_bc_certificate_{TAG}.json"
ALL_REPORT_PATH = CERT_DIR / f"certificate_{TAG}_all.json"
BLOCKS_PATH = CERT_DIR / f"region_b_blocks_arb_{TAG}.csv"

 # Arb ball arithmetic remains outward-rounded at this precision. 128 bits
 # give far more than the decimal accuracy needed for the certificate margins
 # while keeping the finite coefficient tables practical at larger M1.
ctx.prec = ARB_PRECISION_BITS
base = importlib.import_module("04_certify_region_a")

EULER_PRIMES = [int(p) for p in CONFIG.get("Euler_primes", [])]
P_CUTOFF = max(EULER_PRIMES, default=5)
# Evaluate the finite convolution head directly and bound the remaining
# coefficients by the explicit Arb integral tails below. A cutoff of 200000
# keeps the divisor-tail allowance small enough for the saved region-(b)
# certificates; the remaining positive sum is rigorously covered by tail_sum.
BOTTOM_SUM_CUTOFF = 200000
DIRECT_SUM_CUTOFF = 4096
BLOCK_RATIO = 1.08
if CONFIG.get("D1_bottom_certificate"):
    # In D-specific reruns the expensive lower-edge convolution is inherited
    # from its verified D=1 certificate. A shorter direct head is then enough;
    # the remaining positive sum is still bounded by tail_sum's Arb integral.
    DIRECT_SUM_CUTOFF = 1024


def fmt(x: object) -> str:
    return str(x)


def pos(x: arb) -> bool:
    return bool(x > 0)


def max_ball(values: list[arb]) -> arb:
    return base.arb_max(values)


def min_ball(values: list[arb]) -> arb:
    return base.arb_min(values)


def chi_d(n: int) -> int:
    return base.chi_d(n)


def xm(n: int, t: arb) -> arb:
    return 4 * arb.pi() * n * n / M - arb.pi() * t / 4


class Tables:
    """Reusable rigorous logarithms and heat weights for positive integers."""

    def __init__(self, nmax: int, t: arb, y: arb):
        self.logs = [arb(0)] * (nmax + 1)
        self.b = [arb(0)] * (nmax + 1)
        self.ny = [arb(0)] * (nmax + 1)
        self.logs[1] = arb(0)
        self.b[1] = arb(1)
        self.ny[1] = arb(1)
        for n in range(2, nmax + 1):
            ln = arb(n).log()
            self.logs[n] = ln
            self.b[n] = (t * ln * ln / 4).exp()
            self.ny[n] = (y * ln).exp()
            if n % 10000 == 0:
                print(f"  Arb coefficient tables: {n}/{nmax}", flush=True)


def log_integral_bound(sigma: arb, t: arb, lo: int, hi: int) -> arb:
    """Upper bound for integral_lo^hi exp((1-s)log u+t log²u/4) dlog u."""
    if hi <= lo:
        return arb(0)
    llo = arb(lo).log()
    lhi = arb(hi).log()
    f_lo = ((1 - sigma) * llo + t * llo * llo / 4).exp()
    f_hi = ((1 - sigma) * lhi + t * lhi * lhi / 4).exp()
    return max_ball([f_lo, f_hi]) * (lhi - llo)


def tail_sum(tables: Tables, t: arb, sigma: arb, lo: int, hi: int) -> arb:
    """Rigorous sum bound, splitting the log-convex summand at its minimum."""
    if hi <= lo:
        return arb(0)

    # The summand n^(-sigma) exp(t log(n)^2/4) decreases up to
    # log(n)=2 sigma/t and increases after that. Pick a split integer using
    # the midpoint, then prove both monotonicity inequalities with Arb.
    turn_log = 2 * sigma / t
    try:
        j = math.floor(math.exp(float(turn_log.mid())))
    except OverflowError:
        j = hi
    j = min(hi, max(lo, j))
    while j > lo and not pos(sigma - t * arb(j).log() / 2):
        j -= 1
    while j < hi and not pos(t * arb(j + 1).log() / 2 - sigma):
        j += 1
    if j > lo and not pos(sigma - t * arb(j).log() / 2):
        raise ArithmeticError("Could not certify decreasing half of a tail sum.")
    if j < hi and not pos(t * arb(j + 1).log() / 2 - sigma):
        raise ArithmeticError("Could not certify increasing half of a tail sum.")

    # On the decreasing side, each right-endpoint value is bounded by the
    # preceding unit interval. On the increasing side, use the following
    # interval and add the final endpoint explicitly.
    ans = log_integral_bound(sigma, t, lo, j)
    if j + 1 < hi:
        ans += log_integral_bound(sigma, t, j + 1, hi)
    log_hi = arb(hi).log()
    ans += (t * log_hi * log_hi / 4 - sigma * log_hi).exp()
    return ans


def sum_bound(tables: Tables, t: arb, sigma: arb, nmax: int,
              character: bool = False) -> arb:
    if nmax < 1:
        return arb(0)
    direct = min(nmax, DIRECT_SUM_CUTOFF)
    ans = arb(0)
    for n in range(1, direct + 1):
        if not character or chi_d(n):
            ans += tables.b[n] * (-sigma * tables.logs[n]).exp()
    if nmax > direct:
        ans += tail_sum(tables, t, sigma, direct, nmax)
    return ans


def euler_bounds(t: arb, y: arb, x: arb) -> dict[str, arb]:
    sigma = base.sigma_plus_lower(x, y, t)
    pvals = []
    low = arb(1)
    up = arb(1)
    angle = arb(0)
    prime_list = EULER_PRIMES or [
        p for p in range(2, P_CUTOFF + 1)
        if not any(p % q == 0 for q in range(2, math.isqrt(p) + 1))
    ]
    for p in prime_list:
        if any(p % q == 0 for q in range(2, math.isqrt(p) + 1)) or M % p == 0:
            continue
        lp = arb(p).log()
        bp = (t * lp * lp / 4).exp()
        u = bp * (-sigma * lp).exp()
        if not pos(arb(1) - u):
            raise ArithmeticError(f"Euler factor for p={p} is not certified below 1.")
        pvals.append((p, u))
        low *= 1 - u
        up *= 1 + u
        angle += u.asin()
    return {"sigma": sigma, "L": low, "U": up, "angle": angle,
            "prime_factors": pvals}


def sector_distance(prod: dict[str, arb], modulus_lower: arb,
                    phase_upper: arb) -> arb:
    total_angle = prod["angle"] + phase_upper
    if not pos(arb.pi() - total_angle):
        return arb(-1)
    corner = (total_angle - arb.pi() / 2).nonnegative_part()
    return prod["L"] * modulus_lower * corner.cos()


def error_c_coarse(x: arb, y: arb, t: arb) -> arb:
    """Pointwise equation (epsilon_C_local), with the 3.33 sqrt(m) bound."""
    pi = arb.pi()
    qlog = (M * x / (4 * pi)).log()
    tp = x / 2 + pi * t / 8
    d0 = x / 2 - arb(5) / 4
    v = (tp / arb("7.49")).sqrt() - arb(3) / 2
    kfac = ((qlog**2 + pi**2 / 4).sqrt() / 4 + arb("1.54")) / (x - arb("2.5"))
    lp = (12 * ((1 + y) / 2) ** 2 + 13) / (24 * d0)
    lm = (12 * ((1 - y) / 2) ** 2 + 13) / (24 * d0)
    bstar = arb("3.33") * arb(M).sqrt()
    s1 = base.s_phase(y)
    return (
        kfac.exp()
        * (M * tp / (2 * pi)) ** (-(1 + y) / 4)
        * (-t * qlog**2 / 16).exp()
        * (
            bstar * (lp.exp() + lm.exp())
            + (2 * arb(base.PHI_M) / (5 * v)) * (2 / d0).exp() * s1
        )
    )


def error_ab_finite(tables: Tables, x: arb, y: arb, t: arb, nmax: int) -> arb:
    """Finite local majorant from equation (epsilon_AB_finite)."""
    pi = arb.pi()
    q = M * x / (4 * pi)
    ell = q.log()
    theta = (1 - y) / 2 + (3 + y) * t / (2 * x**2)
    delta = (q * (1 + pi * t / (4 * x))).sqrt()
    am = arb("0.002") + arb(M).log() / 3800
    gmax = (
        D_CAP * am
        + D_CAP * (1 + pi * t / (4 * x)).log() / 2
        + D_CAP * t * delta.log() / (2 * (x - 2))
    ).exp()
    dden = x - arb("2.5")
    out = arb(0)
    for n in range(1, nmax + 1):
        ln = tables.logs[n]
        Ln = ell - 2 * ln
        Hn = (-t * ln * (ell - ln) / 4).exp()
        eta = ((t**2 * Ln**2 / 16 + arb(M).log() / 2250 + arb("1.3")) / dden).exp() - 1
        out += ((-1 + theta) * ln).exp() * Hn * eta
    return (1 + gmax) * out


def eps_local(x: arb, y: arb, t: arb, tables: Tables | None = None,
              nmax: int | None = None) -> tuple[arb, arb, arb]:
    if tables is not None and nmax is not None and nmax < len(tables.logs):
        eab_finite = error_ab_finite(tables, x, y, t, nmax)
        ea = min_ball([base.error_ab_uniform(x, y, t), eab_finite])
    else:
        ea = base.error_ab_uniform(x, y, t)
    ec = error_c_coarse(x, y, t)
    return ea + ec, ea, ec


def block_top_bounds(t: arb, prod: dict[str, arb], tables: Tables,
                     mlo: int, mhi: int) -> dict[str, arb | int]:
    """D-dependent upper-edge certificate, keeping M fixed on a block."""
    pi = arb.pi()
    xx = arb(X_TEXT)
    xlo = max_ball([xx, xm(mlo, t)])
    xhi = min_ball([xm(mhi + 1, t), xm(M1, t)])
    qlo = M * xlo / (4 * pi)
    am = arb("0.002") + arb(M).log() / 3800
    sigma = base.sigma_plus_lower(xlo, Y_CERT, t)
    gamma = (Y_CERT * (am - qlo.log() / 2)).exp()
    kappa = t * Y_CERT / (2 * (xlo - 2))
    nu = M * t / 16
    qtop = sum_bound(tables, t, sigma, mhi, character=True) - 1
    # Split the reflected sum at Mlo.  For n <= Mlo use the exact q^{-D/2}n^D
    # factor; for n > Mlo use q >= Mlo^2 - nu and the integral tail bound.
    qtop += gamma * sum_bound(
        tables, t, sigma - Y_CERT - kappa, mlo, character=True
    )
    qtop += (am * Y_CERT).exp() * (1 - nu / (arb(mlo) ** 2)) ** (-Y_CERT / 2) * tail_sum(
        tables, t, sigma - kappa, mlo, mhi
    )
    eps_top, eps_ab_top, eps_c_top = eps_local(xlo, Y_CERT, t, tables, mhi)
    top_clearance = sector_distance(prod, 1 - qtop, qtop.asin()) - prod["U"] * eps_top
    return {
        "Mlo": mlo, "Mhi": mhi, "xlo": xlo, "xhi": xhi,
        "Qtop": qtop, "eps_top": eps_top,
        "eps_ab_top": eps_ab_top, "eps_c_top": eps_c_top,
        "top_clearance": top_clearance,
    }


def block_bounds(t: arb, y: arb, prod: dict[str, arb], tables: Tables,
                 mlo: int, mhi: int) -> dict[str, arb | int]:
    pi = arb.pi()
    xx = arb(X_TEXT)
    xlo = max_ball([xx, xm(mlo, t)])
    xhi = min_ball([xm(mhi + 1, t), xm(M1, t)])
    qlo = M * xlo / (4 * pi)
    am = arb("0.002") + arb(M).log() / 3800
    nu = M * t / 16
    sigma = base.sigma_plus_lower(xlo, Y_CERT, t)
    gamma = (Y_CERT * (am - qlo.log() / 2)).exp()
    kappa = t * Y_CERT / (2 * (xlo - 2))

    qtop = sum_bound(tables, t, sigma, mhi, character=True) - 1
    qtop += gamma * sum_bound(
        tables, t, sigma - Y_CERT - kappa, mlo, character=True
    )
    qtop += (am * Y_CERT).exp() * (1 - nu / (arb(mlo) ** 2)) ** (-Y_CERT / 2) * tail_sum(
        tables, t, sigma - kappa, mlo, mhi
    )
    eps_top, eps_ab_top, eps_c_top = eps_local(xlo, Y_CERT, t, tables, mhi)
    top_clearance = sector_distance(prod, 1 - qtop, qtop.asin()) - prod["U"] * eps_top

    # Lower edge: form the Euler-product convolution coefficients. The
    # maximum is taken over the finitely many coefficient states in the block.
    y = arb(Y_TEXT)
    sig_bottom = base.sigma_plus_lower(xlo, y, t)
    r = (am * y - y * qlo.log() / 2).exp()
    if not pos(1 - r):
        raise ArithmeticError(f"The lower-edge factor r is not below 1 in M={mlo}..{mhi}.")
    cfac = (1 - r) / (1 + r)
    prime_list = EULER_PRIMES or [
        p for p in range(2, P_CUTOFF + 1)
        if not any(p % q == 0 for q in range(2, math.isqrt(p) + 1))
    ]
    primes = [p for p in prime_list
              if not any(p % q == 0 for q in range(2, math.isqrt(p) + 1))
              and M % p != 0]
    divisors = [1]
    lambda_d = {1: arb(1)}
    for p in primes:
        bp = (t * arb(p).log()**2 / 4).exp()
        for old_d in list(divisors):
            new_d = old_d * p
            divisors.append(new_d)
            lambda_d[new_d] = -lambda_d[old_d] * bp
    divisor_product = math.prod(primes)
    size = min(BOTTOM_SUM_CUTOFF, divisor_product * mhi)
    weight = [arb(0)] * (size + 1)
    for n in range(1, size + 1):
        weight[n] = (-sig_bottom * arb(n).log()).exp()

    y_terms = arb(0)
    for n in range(2, size + 1):
        ch = chi_d(n)
        if not ch:
            continue
        events: list[tuple[int, arb, arb]] = []
        beta = arb(0)
        alpha = arb(0)
        for d in divisors:
            if n % d:
                continue
            k = n // d
            if k > mhi:
                continue
            contribution = ch * lambda_d[d] * tables.b[k]
            acontribution = contribution * tables.ny[k]
            if k <= mlo:
                beta += contribution
                alpha += acontribution
            else:
                events.append((k, contribution, acontribution))

        candidates: list[arb] = [
            max_ball([(beta - r * alpha).abs_upper(),
                      cfac * (beta + r * alpha).abs_upper()])
        ]
        events.sort(key=lambda e: e[0])
        for _, dbeta, dalpha in events:
            beta += dbeta
            alpha += dalpha
            candidates.append(
                max_ball([(beta - r * alpha).abs_upper(),
                          cfac * (beta + r * alpha).abs_upper()])
            )
        vmax = max_ball(candidates)
        y_terms += vmax * weight[n]

    # Terms beyond the finite coefficient table are bounded by the four
    # divisor tails. This is the same explicit tail allowance as the screen,
    # now evaluated with outward-rounded Arb balls.
    rest = arb(0)
    for d in divisors:
        lam = lambda_d[d].abs_upper()
        lbound = size // d
        if lbound < mhi:
            if lbound == 0:
                # For a divisor larger than the finite convolution cutoff,
                # none of its k=1,...,Mhi terms is in the explicit head.
                # Bound that whole tail with the positive sum majorant,
                # which includes the k=1 term and avoids log(0).
                rest += lam * arb(d) ** (-sig_bottom) * (
                    sum_bound(tables, t, sig_bottom, mhi)
                    + r * sum_bound(tables, t, sig_bottom - y, mhi)
                )
            else:
                rest += lam * arb(d) ** (-sig_bottom) * (
                    tail_sum(tables, t, sig_bottom, lbound, mhi)
                    + r * tail_sum(tables, t, sig_bottom - y, lbound, mhi)
                )
    F = 1 - r - y_terms - rest

    z = prod["U"] * r * ((kappa * arb(mhi).log()).exp() - 1) * sum_bound(
        tables, t, sig_bottom - y, mhi
    )
    eps_bottom, eps_ab_bottom, eps_c_bottom = eps_local(xlo, y, t, tables, mhi)
    bottom_clearance = F - z - prod["U"] * eps_bottom
    return {
        "Mlo": mlo, "Mhi": mhi, "xlo": xlo, "xhi": xhi,
        "Qtop": qtop, "eps_top": eps_top,
        "eps_ab_top": eps_ab_top, "eps_c_top": eps_c_top,
        "top_clearance": top_clearance,
        "Fbottom": F, "Zbottom": z, "eps_bottom": eps_bottom,
        "eps_ab_bottom": eps_ab_bottom, "eps_c_bottom": eps_c_bottom,
        "bottom_clearance": bottom_clearance,
    }


def far_tail(t: arb, y: arb, tables: Tables) -> dict[str, arb | bool | int]:
    pi = arb.pi()
    K = math.floor((M * arb(X_TEXT) / (4 * pi)).sqrt().mid())
    x1 = xm(M1, t)
    ell = (M * x1 / (4 * pi)).log()
    rho = t / 4 * (pi * t / (4 * x1)).log1p() + 2 * t / x1**2
    kap = t * D_CAP / (2 * (x1 - 2))
    am = arb("0.002") + arb(M).log() / 3800
    G = (D_CAP * am).exp() * (
        1 + pi * t / (4 * x1)
    ) ** (D_CAP / 2)
    logM = arb(M1).log()
    sigp = (1 + y) / 2 + t * logM / 2 - rho
    sigm = sigp - y - kap

    A1 = arb(0)
    A2 = arb(0)
    for n in range(1, K + 1):
        ln = tables.logs[n]
        A1 += tables.b[n] * (-sigp * ln).exp()
        A2 += tables.b[n] * (-sigm * ln).exp()
    bp = tail_sum(tables, t, sigp, K, M1)
    bm = tail_sum(tables, t, sigm, K, M1)
    A = A1 + bp + G * (arb(M1) ** (-y)) * (A2 + bm)
    Q = A - 1

    monotone1 = pos((1 - y) / 2 - rho - kap)
    rhs = min_ball([t * arb(K).log() / 2, sigm + y - 1])
    monotone2 = pos(rhs - 1 / (logM - arb(K).log()))
    d = (t**2 * ell**2 / 16 + arb(M).log() / 2250 + arb("1.3")) / (x1 - arb("2.5"))
    err_ab = (d.exp() - 1) * A
    err_c = error_c_coarse(x1, y, t)
    eps = err_ab + err_c
    c_clearance = 1 - Q - eps
    prod = euler_bounds(t, y, arb(X_TEXT))
    right_clearance = sector_distance(prod, 1 - Q, Q.asin()) - prod["U"] * eps
    return {
        "M1": M1, "K": K, "X1": x1, "rho1": rho, "kappa1": kap,
        "sigma_prime": sigp, "sigma_double_prime": sigm,
        "monotonicity_condition_1": monotone1,
        "monotonicity_condition_2": monotone2,
        "A_plus_B_upper": A, "Q_c_upper": Q,
        "eAB_c_upper": err_ab, "eC_c_upper": err_c,
        "E_c_upper": eps, "claim_c_clearance_lower": c_clearance,
        "right_edge_sector_clearance_lower": right_clearance,
    }


def verify() -> dict[str, object]:
    reuse_path_text = CONFIG.get("D1_bottom_certificate")
    source = FULL_LEFT_REPORT if FULL_LEFT_REPORT.exists() else BASE_REPORT
    if not source.exists():
        raise FileNotFoundError("Run 04_certify_region_a.py --full-left-only first.")
    base_report = json.loads(source.read_text(encoding="utf-8"))
    if base_report.get("status") not in {"passed", "left-edge data only"} or "left_edge" not in base_report:
        raise ValueError("The Arb left-edge data report is missing or incomplete.")
    validate_full_left_report(base_report)

    t = arb(T_TEXT)
    y = arb(Y_TEXT)
    x = arb(X_TEXT)
    K = math.floor((M * x / (4 * arb.pi())).sqrt().mid())
    sigma_b = base.sigma_plus_lower(x, y, t)
    prime_list = EULER_PRIMES or [
        p for p in range(2, P_CUTOFF + 1)
        if not any(p % q == 0 for q in range(2, math.isqrt(p) + 1))
    ]
    euler_primes = [p for p in prime_list
                    if not any(p % q == 0 for q in range(2, math.isqrt(p) + 1))
                    and M % p != 0]
    prod = euler_bounds(t, y, x)

    # The maximum index used in either the finite blocks or tail proof.
    # Tables are needed only through the finite coefficient cutoff and the
    # initial truncation. Tail endpoints are evaluated directly, so memory
    # does not grow with the potentially large analytic cutoff M1.
    table_limit = (max(DIRECT_SUM_CUTOFF, K) if reuse_path_text
                   else max(BOTTOM_SUM_CUTOFF, DIRECT_SUM_CUTOFF, 6 * K))
    tables = Tables(table_limit, t, y)
    c_report = far_tail(t, y, tables)
    for key in ("monotonicity_condition_1", "monotonicity_condition_2"):
        if c_report[key] is not True:
            raise ArithmeticError(f"Region-(c) monotonicity condition failed: {key}.")
    if not pos(c_report["claim_c_clearance_lower"]):
        raise ArithmeticError("Region-(c) analytic tail inequality is not positive.")
    if not pos(c_report["right_edge_sector_clearance_lower"]):
        raise ArithmeticError("Region-(b) right-edge sector inequality is not positive.")

    # Left side: use the independently generated Arb enclosures from step 09.
    la = arb(base_report["left_edge"]["L_a_lower_bound"])
    psi = arb(base_report["left_edge"]["psi_a_upper_bound_radians"])
    left_prod = sector_distance(prod, la, psi)
    eps_left, _, _ = eps_local(x, y, t)
    left_clearance = left_prod - prod["U"] * eps_left
    if not pos(left_clearance):
        raise ArithmeticError("Region-(b) left-edge sector inequality is not positive.")

    reuse_bottom: dict[str, object] | None = None
    if reuse_path_text:
        reuse_path = Path(reuse_path_text)
        if not reuse_path.exists():
            raise FileNotFoundError(f"D=1 bottom-edge certificate not found: {reuse_path}")
        reuse_report = json.loads(reuse_path.read_text(encoding="utf-8"))
        rb = reuse_report.get("region_b", {})
        domain = rb.get("left_edge_domain", {})
        if (reuse_report.get("status") != "passed"
                or rb.get("all_four_edges_certified") is not True
                or Fraction(str(domain.get("y_min", "0"))) != Fraction(Y_TEXT)
                or Fraction(str(domain.get("y_max", "0"))) != 1
                or Fraction(str(reuse_report.get("X", "0"))) != Fraction(X_TEXT)
                or Fraction(str(reuse_report.get("t0", "0"))) != Fraction(T_TEXT)
                or Fraction(str(reuse_report.get("y0", "0"))) != Fraction(Y_TEXT)
                or int(reuse_report.get("m", -1)) != M
                or int(reuse_report.get("d", 0)) != D_CHAR
                or int(rb.get("M_range", [-1, -1])[0]) != K
                or int(rb.get("M_range", [-1, -1])[1]) != M1):
            raise ValueError("The supplied D=1 certificate does not cover the same lower edge and M-range.")
        reuse_bottom = rb

    blocks: list[dict[str, arb | int]] = []
    adaptive_splits = 0
    mlo = K
    while mlo <= M1:
        mhi = min(M1, max(mlo, math.floor(mlo * BLOCK_RATIO)))
        print(f"Arb region (b): testing M={mlo}..{mhi}", flush=True)
        while True:
            result = (block_top_bounds(t, prod, tables, mlo, mhi)
                      if reuse_bottom is not None
                      else block_bounds(t, y, prod, tables, mlo, mhi))
            top_ok = pos(result["top_clearance"])
            bottom_ok = reuse_bottom is not None or pos(result["bottom_clearance"])
            if top_ok and bottom_ok:
                break
            if mhi == mlo:
                raise ArithmeticError(
                    f"A one-value M block fails at M={mlo}: "
                    f"top={result['top_clearance']}, "
                    f"bottom={result.get('bottom_clearance', 'reused D=1 certificate')}."
                )
            # Start with the usual geometric block. Near the initial
            # truncation, the coefficient envelope can be too coarse, so
            # shorten the interval until both Arb clearances are positive.
            print(f"  subdividing failed block M={mlo}..{mhi}; "
                  f"top={result['top_clearance']}, "
                  f"bottom={result.get('bottom_clearance', 'reused')}", flush=True)
            mhi = mlo if mhi - mlo <= 1 else mlo + (mhi - mlo) // 2
            adaptive_splits += 1
        blocks.append(result)
        if len(blocks) % 5 == 0:
            print(f"Arb region (b): certified {len(blocks)} blocks; M={mlo}..{mhi}")
        mlo = mhi + 1

    min_top = min_ball([b["top_clearance"] for b in blocks])
    if reuse_bottom is None:
        min_bottom = min_ball([b["bottom_clearance"] for b in blocks])
        max_eab = max_ball([max_ball([b["eps_ab_top"], b["eps_ab_bottom"]]) for b in blocks])
        max_ec = max_ball([max_ball([b["eps_c_top"], b["eps_c_bottom"]]) for b in blocks])
    else:
        min_bottom = arb(reuse_bottom["minimum_bottom_edge_clearance_lower"])
        max_eab = max_ball([
            max_ball([b["eps_ab_top"] for b in blocks]),
            arb(reuse_bottom["maximum_finite_block_eAB_upper"]),
        ])
        max_ec = max_ball([
            max_ball([b["eps_c_top"] for b in blocks]),
            arb(reuse_bottom["maximum_finite_block_eC_upper"]),
        ])
    with BLOCKS_PATH.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.writer(stream)
        writer.writerow(["Mlo", "Mhi", "xlo", "xhi", "Qtop_upper",
                         "top_clearance_lower", "Fbottom_lower", "Zbottom_upper",
                         "epsilon_bottom_upper", "bottom_clearance_lower",
                         "eAB_top_upper", "eC_top_upper",
                         "eAB_bottom_upper", "eC_bottom_upper"])
        for b in blocks:
            writer.writerow([b["Mlo"], b["Mhi"], fmt(b["xlo"]), fmt(b["xhi"]),
                             fmt(b["Qtop"]), fmt(b["top_clearance"]),
                             fmt(b.get("Fbottom", "inherited")), fmt(b.get("Zbottom", "inherited")),
                             fmt(b.get("eps_bottom", "inherited")), fmt(b.get("bottom_clearance", "inherited")),
                             fmt(b["eps_ab_top"]), fmt(b["eps_c_top"]),
                             fmt(b.get("eps_ab_bottom", "inherited")), fmt(b.get("eps_c_bottom", "inherited"))])

    return {
        "status": "passed",
        "arithmetic": f"python-flint Arb ball arithmetic, {ctx.prec}-bit precision",
        "precision_bits": ctx.prec,
        "finite_coefficient_cutoff": BOTTOM_SUM_CUTOFF,
        "m": M, "d": D_CHAR, "X": X_TEXT, "t0": T_TEXT, "y0": Y_TEXT,
        "Euler_prime_set": euler_primes,
        "M1": M1,
        "Euler_sigma_b_lower": fmt(sigma_b),
        "Euler_L_lower": fmt(prod["L"]),
        "Euler_U_upper": fmt(prod["U"]),
        "Euler_angle_upper_radians": fmt(prod["angle"]),

        "region_b": {
            "left_edge_certificate": str(source),
        "left_edge_domain": {"x": X_TEXT, "t": T_TEXT, "y_min": Y_TEXT, "y_max": D_CAP_TEXT},
            "L_a_lower_bound": fmt(la), "psi_a_upper_bound_radians": fmt(psi),
            "M_range": [K, M1], "maximum_block_ratio": BLOCK_RATIO,
            "adaptive_block_splits": adaptive_splits,
            "blocks_certified": len(blocks),
            "left_edge_clearance_lower": fmt(left_clearance),
            "right_edge_clearance_lower": fmt(c_report["right_edge_sector_clearance_lower"]),
            "minimum_top_edge_clearance_lower": fmt(min_top),
            "minimum_bottom_edge_clearance_lower": fmt(min_bottom),
            "maximum_finite_block_eAB_upper": fmt(max_eab),
            "maximum_finite_block_eC_upper": fmt(max_ec),
            "bottom_edge_certificate_reused": str(reuse_path_text) if reuse_bottom is not None else None,
            "bottom_edge_certificate_method": (
                "Inherited from the D=1 certificate: same y=y0 edge and M-range; its eAB envelope is no smaller."
                if reuse_bottom is not None else "Recomputed blockwise with Arb."
            ),
            "all_four_edges_certified": True,
            "block_csv": str(BLOCKS_PATH),
        },
        "region_c": {k: (fmt(v) if isinstance(v, arb) else v)
                     for k, v in c_report.items()},
        "scope": "Arb inequalities for regions (b) and (c) for the selected (m,d,t0,y0,X); the exploratory X scan is not a global-max interval proof",
    }


def validate_full_left_report(report: dict) -> None:
    """Reject stale parameters and certificates covering only the moving strip."""
    for key, expected in (("m", M), ("d", D_CHAR), ("X", X_TEXT),
                          ("t0", T_TEXT), ("y0", Y_TEXT)):
        if key not in report or Fraction(str(report[key])) != Fraction(str(expected)):
            raise ValueError(f"Left-edge certificate parameter mismatch: {key}.")
    edge = report["left_edge"]
    if (edge.get("full_height_certified") is not True
        or Fraction(str(edge.get("y_upper_exact", "0"))) != Fraction(D_CAP_TEXT)
        or Fraction(str(edge.get("y_lower_exact", "0"))) != Fraction(Y_TEXT)):
        raise ValueError("Region (b) requires the full left edge y0 <= y <= D_cap; run --full-left-only.")


def main() -> None:
    CERT_DIR.mkdir(parents=True, exist_ok=True)
    print(f"Arb precision: {ctx.prec} bits; m={M}, d={D_CHAR}; D={D_CAP_TEXT}; M1={M1}")
    # Never leave a stale 'passed' result after a failed recheck.
    pending = {"status": "in progress", "m": M, "d": D_CHAR,
               "X": X_TEXT, "t0": T_TEXT, "y0": Y_TEXT}
    REPORT_PATH.write_text(json.dumps(pending, indent=2) + "\n")
    ALL_REPORT_PATH.write_text(json.dumps(pending, indent=2) + "\n")
    report = verify()
    REPORT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Region-(b)/(c) certificate: {REPORT_PATH}")
    if BASE_REPORT.exists():
        combined = json.loads(BASE_REPORT.read_text(encoding="utf-8"))
        region_a_ok = (combined.get("status") == "passed"
                       and combined.get("region_a", {}).get("all_polygon_windings_isolate_zero") is True
                       and combined.get("region_a", {}).get("all_endpoint_and_moving_time_margins_positive") is True)
        for key, expected in (("m", M), ("X", X_TEXT), ("t0", T_TEXT), ("y0", Y_TEXT)):
            region_a_ok = region_a_ok and key in combined and Fraction(str(combined[key])) == Fraction(str(expected))
        if "d" in combined:
            region_a_ok = region_a_ok and int(combined["d"]) == D_CHAR
        if FULL_LEFT_REPORT.exists():
            combined["left_edge_full_region_b"] = json.loads(FULL_LEFT_REPORT.read_text())["left_edge"]
        combined["region_b_c"] = {
            "status": report["status"],
            "region_b": report["region_b"],
            "region_c": report["region_c"],
            "Euler_product_bounds": {
                key: report[key] for key in (
                    "Euler_prime_set", "Euler_sigma_b_lower", "Euler_L_lower",
                    "Euler_U_upper", "Euler_angle_upper_radians",
                )
            },
        }
        if region_a_ok:
            combined["status"] = "passed"
            combined["scope"] = (
                f"Regions (a), (b), and (c) were checked for the selected m={M}, d={D_CHAR} candidate. "
                "The exploratory grid search for X is not a global-max interval proof."
            )
        else:
            combined["status"] = "regions (b) and (c) passed; region (a) unverified"
            combined["scope"] = (
                f"Regions (b) and (c), and the left-edge data used by (b), were checked for "
                f"m={M}, d={D_CHAR}; the full region-(a) box was not certified. "
                "The exploratory grid search for X is not a global-max interval proof."
            )
        ALL_REPORT_PATH.write_text(json.dumps(combined, indent=2) + "\n", encoding="utf-8")
        print(f"Combined certificate: {ALL_REPORT_PATH}")
    else:
        print("No region-(a) certificate was present; wrote the independent (b)/(c) report only.")
    print("Status: passed")


if __name__ == "__main__":
    main()
