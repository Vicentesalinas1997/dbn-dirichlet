#!/usr/bin/env python3
"""Independent Arb checks for the selected conductor/discriminant region-(a) GP meshes.

This program re-evaluates the E=50 Taylor form of f_t^L with python-flint's
Arb/Acb ball arithmetic.  It uses the GP time mesh as input, but recomputes
every boundary value, the spatial/time derivative majorants, and the error
envelopes with outward-rounded balls.  The analytic E=50 truncation bound is
added to every value.  The GP floating-point values are not trusted as data.

Run from this folder after 03_region_a.gp has produced its selected-character CSV files:

    python3 -m venv .venv-arb
    .venv-arb/bin/python -m pip install python-flint
    ../codigosfinales/.venv-arb/bin/python 04_certify_region_a.py

The script reads the selected (m,d,X,t0,y0) candidate exported by 03_export_gp_config.py.
It certifies the sampled-and-interpolated region-(a) boundary and the left
edge evaluation mesh.  It does not certify the separate region-(b)/(c)
conditions or the no-Siegel-zero hypothesis.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import os
from fractions import Fraction
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable

try:
    from flint import acb, acb_poly, arb, ctx
except ImportError as exc:  # pragma: no cover - exercised by users without dependency
    raise SystemExit(
        "python-flint is required. Install it with "
        "'.venv-arb/bin/python -m pip install python-flint'."
    ) from exc

PRECISION_BITS = 256
ctx.prec = PRECISION_BITS

ROOT = Path(__file__).resolve().parent
OUTPUT = Path(os.environ.get("POLYMATH_OUTPUT", ROOT / "output"))
CONFIG_PATH = Path(os.environ.get("POLYMATH_CONFIG", OUTPUT / "selected_candidate.json"))
if not CONFIG_PATH.exists():
    raise SystemExit("Run 03_export_gp_config.py before the Arb verification.")
CONFIG = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
M_CHAR = int(CONFIG["m"])
D_CHAR = int(CONFIG["d"])
PARITY_A = 0 if D_CHAR > 0 else 1
X_TEXT = str(CONFIG["X"])
Y0_TEXT = str(CONFIG["y0"])
T0_TEXT = str(CONFIG["t0"])
D_CAP_TEXT = str(CONFIG.get("D_cap", "1"))
D_CAP = arb(D_CAP_TEXT)
GEOMETRY = CONFIG.get("geometry_mode", "moving_strip")
if GEOMETRY not in {"moving_strip", "fixed_box"}:
    raise ValueError("geometry_mode must be moving_strip or fixed_box.")
_m_override = os.environ.get("POLYMATH_M_OVERRIDE")
M = (int(_m_override) if _m_override is not None else
     math.floor(math.sqrt(M_CHAR * (float(X_TEXT) + math.pi * float(Fraction(T0_TEXT)) / 4)
                          / (4 * math.pi))))
N0 = (M + 1) // 2
E_TERMS = 50
ETA_NUM = arb("1e-8")
IMAG = acb(0, 1)
TAG = f"m{M_CHAR}_d{D_CHAR}"
BOUNDARY_DIR = OUTPUT / "gp_region_a_full_boundary_time"
LEFT_DIR = OUTPUT / "gp_region_a_left_edge"
BOUNDARY_CSV = BOUNDARY_DIR / f"boundary_time_{TAG}.csv"
BOUNDARY_SUMMARY = BOUNDARY_DIR / f"summary_boundary_time_{TAG}.csv"
LEFT_CSV = LEFT_DIR / f"left_edge_{TAG}.csv"
LEFT_SUMMARY = LEFT_DIR / f"summary_{TAG}.csv"
CERT_DIR = OUTPUT / f"arb_certification_{TAG}"
from quadratic_characters import character_values, euler_phi

# Build the full residue table vectorially; trial division once per residue
# becomes prohibitively slow when the selected conductor is near 400000.
CHI_LOOKUP = [0] + [int(v) for v in character_values(D_CHAR, M_CHAR - 1)]
PHI_M = euler_phi(M_CHAR)


def arb_min(values: Iterable[arb]) -> arb:
    """Interval enclosure of the minimum of real interval inputs."""
    it = iter(values)
    out = next(it)
    for value in it:
        out = (out + value - abs(out - value)) / 2
    return out


def arb_max(values: Iterable[arb]) -> arb:
    """Interval enclosure of the maximum of real interval inputs."""
    it = iter(values)
    out = next(it)
    for value in it:
        out = (out + value + abs(out - value)) / 2
    return out


def arb_sum(values: Iterable[arb]) -> arb:
    out = arb(0)
    for value in values:
        out += value
    return out


def acb_sum(values: Iterable[acb]) -> acb:
    out = acb(0)
    for value in values:
        out += value
    return out


def chi_d(n: int) -> int:
    return CHI_LOOKUP[n % M_CHAR]


def parse_last_run(path: Path) -> list[dict[str, str]]:
    """Read the last complete GP CSV run (GP appends on some setups)."""
    if not path.exists():
        raise FileNotFoundError(f"Missing GP output: {path}")
    runs: list[list[dict[str, str]]] = []
    header: list[str] | None = None
    current: list[dict[str, str]] = []
    with path.open(newline="", encoding="utf-8") as stream:
        for fields in csv.reader(stream):
            if not fields:
                continue
            if fields[0] in {"j", "m"}:
                if current:
                    runs.append(current)
                    current = []
                header = fields
                continue
            if header is None or len(fields) != len(header):
                continue
            row = dict(zip(header, fields))
            if header[0] == "j" and row.get("j", "") == "0" and current:
                runs.append(current)
                current = []
            current.append(row)
    if current:
        runs.append(current)
    if not runs:
        raise ValueError(f"No data rows found in {path}")
    return runs[-1]


def parse_last_summary(path: Path) -> dict[str, str]:
    rows = parse_last_run(path)
    if len(rows) != 1:
        raise ValueError(f"Expected one summary row in {path}, got {len(rows)}")
    return rows[0]


def parse_csv_rows(path: Path) -> list[dict[str, str]]:
    """Read data rows from a GP CSV, ignoring repeated headers if present."""
    if not path.exists():
        raise FileNotFoundError(f"Missing GP output: {path}")
    rows: list[dict[str, str]] = []
    header: list[str] | None = None
    with path.open(newline="", encoding="utf-8") as stream:
        for fields in csv.reader(stream):
            if not fields:
                continue
            if fields[0] in {"j", "m", "M"}:
                header = fields
                continue
            if header is not None and len(fields) == len(header):
                rows.append(dict(zip(header, fields)))
    return rows


def fmt(x: object) -> str:
    return str(x)


def arb_gp(value: str) -> arb:
    """Parse PARI/GP scientific notation, which may put a space before E."""
    return arb(value.strip().replace(" ", "").replace("E", "e"))


def strictly_positive(x: arb) -> bool:
    return bool(x > 0)


def exp(x: arb) -> arb:
    return x.exp()


def alpha(s: acb) -> acb:
    q = acb(M_CHAR) * (s + PARITY_A) / (2 * arb.pi())
    return q.log() / 2 - 1 / (2 * (s + PARITY_A))


def log_m0(s: acb) -> acb:
    w = s + PARITY_A
    return (
        arb(2 * arb.pi()).log() / 2
        + w * (arb(M_CHAR) / arb.pi()).log() / 2
        + (w - 1) * (w / 2).log() / 2
        - w / 2
    )


def log_mt(s: acb, t: arb) -> acb:
    a = alpha(s)
    return t * a * a / 4 + log_m0(s)


def e50_truncation_bound(nmax: int = M) -> arb:
    """The manuscript's global E=50 estimate, with gamma bounded by 2."""
    n0 = (nmax + 1) // 2
    return (
        3
        * nmax
        * arb(n0).sqrt()
        * arb(8).exp()
        * (2 * arb(8) ** E_TERMS)
        / math.factorial(E_TERMS)
    )


@dataclass
class FastTaylor:
    """Arb implementation of the manuscript/GP centered Taylor evaluator."""

    xref: arb
    s0: acb
    log_n0: arb
    coeff_table: list[list[acb]]
    t_cache: dict[str, acb_poly]
    nmax: int
    n0: int

    @classmethod
    def build(cls, x: arb, nmax: int = M) -> "FastTaylor":
        n0 = (nmax + 1) // 2
        xref = x + arb(1) / 2
        s0 = (1 - IMAG * acb(xref)) / 2
        log_n0 = arb(n0).log()
        table = [[acb(0) for _ in range(E_TERMS)] for _ in range(E_TERMS)]

        log_values = [arb(n).log() for n in range(1, nmax + 1)]
        log_n0 = log_values[n0 - 1]
        for n in range(1, nmax + 1):
            chi = chi_d(n)
            if chi == 0:
                continue
            ell = log_values[n - 1] - log_n0
            base = acb(chi) * (-s0 * log_values[n - 1]).exp()
            ell_powers = [arb(1)]
            quad_powers = [arb(1)]
            quad = ell * ell / 4
            for j in range(1, E_TERMS):
                ell_powers.append(ell_powers[-1] * ell / j)
            for i in range(1, E_TERMS):
                quad_powers.append(quad_powers[-1] * quad / i)
            for j in range(E_TERMS):
                row_factor = base * ell_powers[j]
                row = table[j]
                for i in range(E_TERMS):
                    row[i] += row_factor * quad_powers[i]
        return cls(xref, s0, log_n0, table, {}, nmax, n0)

    def polynomial(self, t_text: str) -> tuple[arb, acb_poly]:
        if t_text in self.t_cache:
            t = arb_gp(t_text)
            return t, self.t_cache[t_text]
        t = arb_gp(t_text)
        coefficients: list[acb] = []
        for j in range(E_TERMS):
            total = acb(0)
            t_power = arb(1)
            for i in range(E_TERMS):
                total += self.coeff_table[j][i] * t_power
                t_power *= t
            coefficients.append(total)
        poly = acb_poly(coefficients)
        self.t_cache[t_text] = poly
        return t, poly

    def evaluate(self, x: arb, y: arb, t_text: str) -> acb:
        t, poly = self.polynomial(t_text)
        sp = (1 + acb(y) - IMAG * acb(x)) / 2
        sm = (1 - acb(y) + IMAG * acb(x)) / 2
        alpha_p = alpha(sp)
        alpha_m = alpha(sm)
        sp_star = sp + t * alpha_p / 2
        sm_star = sm + t * alpha_m / 2
        sm_bar_star = sm_star.conjugate()

        shift_p = self.s0 - sp_star + t * self.log_n0 / 2
        shift_m_bar = self.s0 - sm_bar_star + t * self.log_n0 / 2
        pref_p = ((self.s0 - sp_star) * self.log_n0 + t * self.log_n0**2 / 4).exp()
        pref_m_bar = (
            (self.s0 - sm_bar_star) * self.log_n0
            + t * self.log_n0**2 / 4
        ).exp()
        first_sum = pref_p * poly(shift_p)
        second_sum = (pref_m_bar * poly(shift_m_bar)).conjugate()
        gamma = (log_mt(sm, t) - log_mt(sp, t)).exp()
        return first_sum + gamma * second_sum


def add_complex_error(z: acb, error: arb) -> acb:
    """Enlarge each coordinate by error; contains the closed error disk."""
    coordinate_error = arb(0, error)
    return acb(z.real + coordinate_error, z.imag + coordinate_error)


def polygon_points(x: arb, y0: arb, nseg: int) -> list[tuple[arb, arb]]:
    points: list[tuple[arb, arb]] = []
    height = D_CAP - y0
    for k in range(nseg):
        u = arb(k) / nseg
        points.append((x + u, y0))
    for k in range(nseg):
        u = arb(k) / nseg
        points.append((x + D_CAP, y0 + height * u))
    for k in range(nseg):
        u = arb(k) / nseg
        points.append((x + D_CAP - u, D_CAP))
    for k in range(nseg):
        u = arb(k) / nseg
        points.append((x, D_CAP - height * u))
    return points


def polygon_points_interval(
    xleft: arb, xright: arb, ylow: arb, yhigh: arb, nseg: int
) -> list[tuple[arb, arb]]:
    """Counterclockwise polygon for one clipped moving fixed-M stripe."""
    points: list[tuple[arb, arb]] = []
    height = yhigh - ylow
    width = xright - xleft
    if not strictly_positive(width + arb("1e-60")):
        raise ArithmeticError("An active M-stripe has negative width.")
    for k in range(nseg):
        u = arb(k) / nseg
        points.append((xleft + u * width, ylow))
    for k in range(nseg):
        u = arb(k) / nseg
        points.append((xright, ylow + height * u))
    for k in range(nseg):
        u = arb(k) / nseg
        points.append((xright - u * width, yhigh))
    for k in range(nseg):
        u = arb(k) / nseg
        points.append((xleft, yhigh - height * u))
    return points


def polygon_certificate(
    evaluator: FastTaylor,
    t_text: str,
    points: list[tuple[arb, arb]],
    trunc_error: arb,
) -> tuple[arb, arb, arb]:
    values: list[acb] = []
    for x, y in points:
        values.append(add_complex_error(evaluator.evaluate(x, y, t_text), trunc_error))

    min_modulus = arb_min(v.abs_lower() for v in values)
    increments: list[arb] = []
    for j, value in enumerate(values):
        quotient = values[(j + 1) % len(values)] / value
        inc = quotient.arg()
        if not strictly_positive(arb.pi() / 2 - inc.abs_upper()):
            raise ArithmeticError(
                f"Argument increment is not certified inside (-pi/2,pi/2) at t={t_text}, j={j}."
            )
        increments.append(inc)
    turns = arb_sum(increments) / (2 * arb.pi())
    if not (strictly_positive(turns + arb("0.5")) and strictly_positive(arb("0.5") - turns)):
        raise ArithmeticError(f"Winding interval does not isolate 0 at t={t_text}: {turns}")
    max_increment = arb_max(abs(v) for v in increments)
    return min_modulus, turns, max_increment


def sigma_plus_lower(x: arb, y: arb, t: arb) -> arb:
    qlog = (M_CHAR * x / (4 * arb.pi())).log()
    return (1 + y) / 2 + t * qlog / 4 - (3 + y) * t / (2 * x**2)


def error_ab_uniform(x: arb, y0: arb, t: arb, dcap: arb = D_CAP) -> arb:
    q = M_CHAR * x / (4 * arb.pi())
    ell = q.log()
    theta = (1 - y0) / 2 + (3 + y0) * t / (2 * x**2)
    d = (t**2 * ell**2 / 16 + arb(M_CHAR).log() / 2250 + arb("1.3")) / (x - arb("2.5"))
    delta = (q * (1 + arb.pi() * t / (4 * x))).sqrt()
    a_m = arb("0.002") + arb(M_CHAR).log() / 3800
    gmax = (
        dcap * a_m
        + dcap * (1 + arb.pi() * t / (4 * x)).log() / 2
        + dcap * t * delta.log() / (2 * (x - 2))
    ).exp()
    return (d.exp() - 1) * (1 + gmax) * (1 + (delta**theta - 1) / theta)


def error_ab_cell(x: arb, y0: arb, tlo: arb, thi: arb, nmax: int) -> arb:
    """Arb majorant for e_A+e_B on one variable-M fixed-index stripe."""
    pi = arb.pi()
    q = M_CHAR * x / (4 * pi)
    ell = q.log()
    theta = (1 - y0) / 2 + (3 + y0) * thi / (2 * x**2)
    a_m = arb("0.002") + arb(M_CHAR).log() / 3800
    nmax_box = (M_CHAR * (x + 1 + pi * thi / 4) / (4 * pi)).sqrt()
    gmax = (
        D_CAP * a_m
        + D_CAP * (1 + pi * thi / (4 * x)).log() / 2
        + D_CAP * thi * nmax_box.log() / (2 * (x - 2))
    ).exp()
    total = arb(0)
    for n in range(1, nmax + 1):
        ln = arb(n).log()
        h_exponents: list[arb] = []
        for xx in (x, x + 1):
            ell_x = (M_CHAR * xx / (4 * pi)).log()
            for tt in (tlo, thi):
                h_exponents.append(-tt * ln * (ell_x - ln) / 4)
        hmax = arb_max(h_exponents).exp()
        d = (
            thi**2 * (ell - 2 * ln) ** 2 / 16
            + arb(M_CHAR).log() / 2250
            + arb("1.3")
        ) / (x - arb("2.5"))
        eta = d.exp() - 1
        total += arb(n) ** (-1 + theta) * hmax * eta
    return (1 + gmax) * total


def bstar_upper() -> arb:
    gamma_upper = arb("0.577215664901533")
    pi = arb.pi()
    return (pi / (4 * M_CHAR)).exp() * arb(M_CHAR).sqrt() * (
        arb(PHI_M) / (2 * arb(2).sqrt() * M_CHAR)
        + (1 + (2 * pi * M_CHAR).log() / 2 + gamma_upper / 2 + arb(2).log()) / pi
        + arb(2).sqrt() * (-2 * pi * M_CHAR).exp() / (2 * pi**2 * arb(M_CHAR).sqrt())
    )


def s_phase(y: arb) -> arb:
    return (
        arb(27) / 4 * (arb(3) ** y + arb(3) ** (-y))
        + arb(5) / (4 * arb(2).sqrt()) * (arb(2) ** (y / 2) + arb(2) ** (-y / 2))
    )


def error_c_uniform_y(x: arb, y0: arb, t: arb, dcap: arb = D_CAP) -> arb:
    pi = arb.pi()
    q = M_CHAR * x / (4 * pi)
    ell = q.log()
    tp = x / 2 + pi * t / 8
    d0 = x / 2 - arb(5) / 4
    v = (tp / arb("7.49")).sqrt() - arb(3) / 2
    kfac = ((ell**2 + pi**2 / 4).sqrt() / 4 + arb("1.54")) / (x - arb("2.5"))
    lp = (12 * ((1 + dcap) / 2) ** 2 + 13) / (24 * d0)
    lm = (12 * ((1 - y0) / 2) ** 2 + 13) / (24 * d0)
    return (
        kfac.exp()
        * (M_CHAR * tp / (2 * pi)) ** (-(1 + y0) / 4)
        * (-t * ell**2 / 16).exp()
        * (
            bstar_upper() * (lp.exp() + lm.exp())
            + (2 * arb(PHI_M) / (5 * v)) * (2 / d0).exp() * s_phase(dcap)
        )
    )


def derivative_bounds_rectangle(
    x: arb, y0: arb, tlo: arb, thi: arb, nmax: int
) -> tuple[arb, arb]:
    """Arb version of derivative_bounds_rectangle in the GP file."""
    pi = arb.pi()
    qlog = (M_CHAR * x / (4 * pi)).log()
    a_bound = (M_CHAR * (x + 1) / (4 * pi)).log() + pi / 2 + 4 / (x - 2)
    c_bound = arb(1) / 2 + thi / (4 * (x - 2))
    d_bound = pi / 2 + 4 / (x - 2)
    if not strictly_positive(a_bound - arb(nmax).log()):
        raise ArithmeticError("A_L upper bound is not larger than log(M).")

    am = arb("0.002") + arb(M_CHAR).log() / 3800
    log_m = arb(nmax).log()
    dz = arb(0)
    dt = arb(0)
    for n in range(1, nmax + 1):
        ln = arb(n).log()
        plus_exponents: list[arb] = []
        gamma_exponents: list[arb] = []
        for y in (y0, D_CAP):
            for t in (tlo, thi):
                sig = sigma_plus_lower(x, y, t)
                plus_exponents.append(t * ln**2 / 4 - sig * ln)
                gamma_exponents.append(
                    am * y
                    - y * qlog / 2
                    + t * y * log_m / (2 * (x - 2))
                    + y * ln
                    + t * ln**2 / 4
                    - sig * ln
                )
        wplus = arb_max(plus_exponents).exp()
        wgamma = arb_max(gamma_exponents).exp()
        bz = thi * ln / (4 * (x - 2)) + c_bound * a_bound
        bt = (ln * (a_bound - ln) + (a_bound - pi / 2) * d_bound) / 4
        dz += c_bound * wplus * ln + wgamma * bz
        dt += wplus * ln * (a_bound - ln) / 4 + wgamma * bt
    return dz, dt


def verify_taylor_formula(evaluator: FastTaylor, trunc_error: arb, t_text: str) -> dict[str, str]:
    """Compare Arb polynomial and direct finite-sum evaluation at 3 points."""
    x = arb(X_TEXT)
    t = arb(t_text)
    ys = [arb(Y0_TEXT), (arb(Y0_TEXT) + D_CAP) / 2, D_CAP]
    discrepancies: list[arb] = []
    for y in ys:
        fast = evaluator.evaluate(x, y, t_text)
        sp = (1 + acb(y) - IMAG * acb(x)) / 2
        sm = (1 - acb(y) + IMAG * acb(x)) / 2
        sp_star = sp + t * alpha(sp) / 2
        sm_star = sm + t * alpha(sm) / 2
        gamma = (log_mt(sm, t) - log_mt(sp, t)).exp()
        s1 = acb(0)
        s2 = acb(0)
        for n in range(1, evaluator.nmax + 1):
            chi = chi_d(n)
            if not chi:
                continue
            ln = arb(n).log()
            weight = (t * ln**2 / 4).exp()
            s1 += chi * weight * (-sp_star * ln).exp()
            s2 += chi * weight * (-sm_star * ln).exp()
        direct = s1 + gamma * s2
        diff = (direct - fast).abs_upper()
        if not strictly_positive(trunc_error - diff):
            raise ArithmeticError(f"E=50 Taylor discrepancy exceeds its bound: {diff}")
        discrepancies.append(diff)
    return {"max_direct_arb_discrepancy_upper": fmt(arb_max(discrepancies))}


def verify_taylor_remainder_hypotheses(
    x: arb, t0: arb, nmax: int = M
) -> dict[str, str | bool]:
    """Check the explicit coarse hypotheses used in the manuscript's E=50 bound."""
    pi = arb.pi()
    n0 = (nmax + 1) // 2
    log_n0 = arb(n0).log()
    delta0 = (M_CHAR * x / (4 * pi)).sqrt()
    delta_ratio = delta0 / n0
    shift_bound = arb(2).sqrt() / 2 + 9 * t0 / 16
    lambda_bound = t0 * log_n0**2 / 4
    mu_bound = shift_bound * log_n0
    alpha_gap_lower = arb(3).log() - arb(2).log() - 2 / (x - 2)
    gamma_bound = (arb("0.002") + arb(M_CHAR).log() / 3800).exp()

    checks = {
        "log_n0_below_8": strictly_positive(arb(8) - log_n0),
        "delta0_over_n0_above_3_over_2": strictly_positive(delta_ratio - arb(3) / 2),
        "delta0_over_n0_below_11_over_5": strictly_positive(arb(11) / 5 - delta_ratio),
        "centered_shift_below_1": strictly_positive(arb(1) - shift_bound),
        "lambda_below_8": strictly_positive(arb(8) - lambda_bound),
        "mu_below_8": strictly_positive(arb(8) - mu_bound),
        "real_alpha_gap_positive": strictly_positive(alpha_gap_lower),
        "global_gamma_bound_below_2": strictly_positive(arb(2) - gamma_bound),
        "M_between_10_and_5000": 10 <= nmax <= 5000,
    }
    if not all(checks.values()):
        raise ArithmeticError(f"An E=50 truncation-bound hypothesis failed: {checks}")
    return {
        **checks,
        "log_n0_upper": fmt(log_n0),
        "delta0_over_n0": fmt(delta_ratio),
        "centered_shift_upper": fmt(shift_bound),
        "lambda_upper": fmt(lambda_bound),
        "mu_upper": fmt(mu_bound),
        "real_alpha_gap_lower": fmt(alpha_gap_lower),
        "global_gamma_upper": fmt(gamma_bound),
    }


def verify_left_edge(
    evaluator: FastTaylor, trunc_error: arb, x: arb, y0: arb, t_text: str,
    direct_segments: int | None = None,
    full_edge: bool = True,
) -> dict[str, object]:
    if direct_segments is None:
        rows = parse_last_run(LEFT_CSV)
        summary = parse_last_summary(LEFT_SUMMARY)
        nseg = int(summary["Nseg"])
        if len(rows) != nseg + 1:
            raise ValueError(f"Left-edge CSV has {len(rows)} points, expected Nseg+1={nseg+1}.")
        if summary.get("M") != str(M):
            raise ValueError(f"Left-edge truncation is M={summary.get('M')}, expected {M}.")
        gp_radius = arb_gp(rows[0]["radius"])
        gp_dz = arb_gp(summary["Dz"])
    else:
        nseg = int(direct_segments)
        if nseg < 1:
            raise ValueError("The direct left-edge mesh must have at least one segment.")
        gp_radius = None
        gp_dz = None

    t = arb(t_text)
    # Region (b) uses a rectangle up to the configured strip cap D. Its left edge must be
    # certified independently of the shorter final-time edge of region (a).
    ytop = D_CAP if full_edge else (D_CAP**2 - 2 * t).sqrt()
    if not strictly_positive(ytop - y0):
        raise ArithmeticError("The final-time left edge has nonpositive height.")
    if direct_segments is None:
        for j, row in enumerate(rows):
            expected_y = y0 + (ytop - y0) * arb(j) / nseg
            if not strictly_positive(arb("1e-55") - abs(arb_gp(row["y"]) - expected_y)):
                raise ValueError(
                    "The GP left-edge mesh does not cover the requested interval. "
                    "Run --full-left-only for an independent full-height Arb mesh."
                )
    dz_analytic, _ = derivative_bounds_rectangle(x, y0, t, t, M)
    dz = dz_analytic
    spacing_radius = dz * (ytop - y0) / (2 * nseg)
    interpolation_radius = spacing_radius + trunc_error
    if gp_radius is not None and not strictly_positive(
        gp_radius - spacing_radius - ETA_NUM + arb("1e-20")
    ):
        raise ArithmeticError("The GP left-edge interpolation radius is too small.")
    point_moduli: list[arb] = []
    point_args: list[arb] = []
    output_path = CERT_DIR / ("left_edge_full_arb_certificate.csv" if full_edge
                              else "left_edge_arb_certificate.csv")
    with output_path.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.writer(stream)
        writer.writerow(
            ["j", "y", "arb_abs_lower_at_mesh", "interpolated_abs_lower", "arg_lower", "arg_upper"]
        )
        for j in range(nseg + 1):
            y = y0 + (ytop - y0) * arb(j) / nseg
            z = add_complex_error(evaluator.evaluate(x, y, t_text), trunc_error)
            expanded = add_complex_error(z, spacing_radius)
            abs_lower = expanded.abs_lower()
            arg = expanded.arg()
            if not strictly_positive(abs_lower):
                raise ArithmeticError(f"Left-edge interpolation ball contains zero at j={j}.")
            if not strictly_positive(arb.pi() / 2 - arg.abs_upper()):
                raise ArithmeticError(f"Left-edge phase is not a single principal interval at j={j}.")
            point_moduli.append(abs_lower)
            point_args.append(arg.abs_upper())
            writer.writerow(
                [j, fmt(y), fmt(z.abs_lower()), fmt(abs_lower), fmt(arg.lower()), fmt(arg.upper())]
            )

    la = arb_min(point_moduli)
    psi = arb_max(point_args)
    eab = error_ab_uniform(x, y0, t, D_CAP)
    ec = error_c_uniform_y(x, y0, t, D_CAP)
    return {
        "domain": "full left edge for region (b)" if full_edge else "final-time moving region (a)",
        "y_lower_exact": Y0_TEXT,
        "y_upper_exact": D_CAP_TEXT if full_edge else None,
        "full_height_certified": full_edge,
        "points": nseg + 1,
        "Nseg": nseg,
        "Dz_edge_upper_recomputed_with_Arb": fmt(dz),
        "Dz_edge_reported_by_GP": fmt(gp_dz) if gp_dz is not None else "not used",
        "independent_Arb_Dz_edge_upper": fmt(dz_analytic),
        "mesh_source": "GP samples" if direct_segments is None else "independent uniform Arb mesh",
        "GP_interpolation_radius_verified_conservative": True if gp_radius is not None else "not applicable",
        "Taylor_remainder_upper": fmt(trunc_error),
        "interpolation_radius_upper": fmt(interpolation_radius),
        "L_a_lower_bound": fmt(la),
        "psi_a_upper_bound_radians": fmt(psi),
        "eAB_uniform_upper": fmt(eab),
        "eC_uniform_upper": fmt(ec),
        "left_edge_minimum_margin_lower": fmt(la - eab - ec),
        "csv_certificate": str(output_path),
    }


def verify_boundary(
    x: arb,
    y0: arb,
    t0_text: str,
) -> dict[str, object]:
    """Independently certify every active fixed-M stripe in moving region (a)."""
    summaries = parse_csv_rows(BOUNDARY_SUMMARY)
    all_rows = parse_csv_rows(BOUNDARY_CSV)
    if not summaries or not all_rows:
        raise ValueError("The GP multi-M boundary output is empty.")

    by_m: dict[int, list[dict[str, str]]] = {}
    for row in summaries:
        by_m.setdefault(int(row["M"]), [])
    detail_by_m: dict[int, list[dict[str, str]]] = {}
    for row in all_rows:
        detail_by_m.setdefault(int(row["M"]), []).append(row)
    if set(by_m) != set(detail_by_m):
        raise ValueError("GP summary and boundary CSVs contain different M-stripes.")

    t0 = arb(t0_text)
    pi = arb.pi()
    width = arb(1) if GEOMETRY == "fixed_box" else (D_CAP**2 - y0**2).sqrt()
    # Monotonicity of delta(x,t) puts every active index in this integer range.
    mlo = math.floor(math.sqrt(M_CHAR * float(X_TEXT) / (4 * math.pi)))
    mhi = math.floor(math.sqrt(
        M_CHAR * (float(X_TEXT) + float(width.mid()) + math.pi * float(Fraction(t0_text)) / 4)
        / (4 * math.pi)
    ))

    def max_ball(a: arb, b: arb) -> arb:
        # Avoid the severe cancellation in (a + b + |a-b|)/2 when the
        # ordering is already certified by disjoint Arb balls.
        if strictly_positive(a - b):
            return a
        if strictly_positive(b - a):
            return b
        return (a + b + abs(a - b)) / 2

    def min_ball(a: arb, b: arb) -> arb:
        if strictly_positive(a - b):
            return b
        if strictly_positive(b - a):
            return a
        return (a + b - abs(a - b)) / 2

    expected_active: set[int] = set()
    expected_times: dict[int, tuple[arb, arb]] = {}
    for nmax in range(mlo - 1, mhi + 2):
        rawlo = 16 * arb(nmax) ** 2 / M_CHAR - 4 * (x + width) / pi
        rawhi = 16 * arb(nmax + 1) ** 2 / M_CHAR - 4 * x / pi
        tlo = max_ball(arb(0), rawlo)
        thi = min_ball(t0, rawhi)
        # Include a borderline cell conservatively; a positive-width interval
        # will be required if GP reports it as active.
        if nmax in by_m:
            expected_active.add(nmax)
            expected_times[nmax] = (tlo, thi)
        elif float(thi.mid()) > float(tlo.mid()) + 1e-40:
            expected_active.add(nmax)
            expected_times[nmax] = (tlo, thi)
    if set(by_m) != expected_active:
        missing = sorted(expected_active - set(by_m))
        extra = sorted(set(by_m) - expected_active)
        raise ValueError(f"GP did not cover every active M-stripe; missing={missing}, extra={extra}.")

    outpath = CERT_DIR / "region_a_arb_certificate.csv"
    cell_reports: list[dict[str, object]] = []
    min_endpoint_all: arb | None = None
    min_interval_all: arb | None = None
    max_abs_winding = arb(0)
    max_increment = arb(0)
    total_nodes = 0
    with outpath.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.writer(stream)
        writer.writerow([
            "M", "j", "t", "xleft", "xright", "arb_min_modulus_lower",
            "winding_interval", "max_arg_increment_upper", "spatial_radius_upper",
            "eAB_upper", "eC_upper", "Dt_function_upper", "Dt_path_upper",
            "dt_upper", "endpoint_margin_lower", "interval_margin_lower",
        ])
        for nmax in sorted(by_m):
            summary = next(row for row in summaries if int(row["M"]) == nmax)
            rows = sorted(detail_by_m[nmax], key=lambda row: int(row["j"]))
            if not rows:
                raise ValueError(f"M={nmax} has no sampled boundary nodes.")
            if any(int(row["j"]) != j for j, row in enumerate(rows)):
                raise ValueError(f"M={nmax} boundary node indices are not consecutive.")
            nseg = int(summary["Nseg"])
            if nseg < 1:
                raise ValueError(f"M={nmax} has no spatial subdivisions.")
            if len(rows) != int(summary["number_of_time_intervals"]) + 1:
                raise ValueError(f"M={nmax} rows and interval count disagree.")

            tlo, thi = expected_times[nmax]
            gp_tlo = arb_gp(summary["cell_t_start"])
            gp_thi = arb_gp(summary["cell_t_end"])
            if not strictly_positive(gp_thi - gp_tlo):
                raise ValueError(f"M={nmax} does not have positive active time width.")
            # GP prints high-precision endpoints. Their difference from the
            # independently formed Arb endpoint must be contained in a tiny ball.
            # PARI exports irrational clipped x-edges with its configured
            # decimal precision (typically 50 significant digits).  At
            # x≈10^7 the absolute text-rounding error is around 1e-43;
            # allow 1e-40 here, still negligible compared with ETA_NUM.
            endpoint_slack = arb("1e-40")
            if not strictly_positive(endpoint_slack - abs(gp_tlo - tlo)):
                raise ValueError(f"M={nmax} start time does not match the stripe formula.")
            if not strictly_positive(endpoint_slack - abs(gp_thi - thi)):
                raise ValueError(f"M={nmax} end time does not match the stripe formula.")

            trunc_error = e50_truncation_bound(nmax)
            if not strictly_positive(arb("3e-10") - trunc_error):
                raise ArithmeticError(f"E=50 remainder exceeds its stated bound for M={nmax}.")
            if not strictly_positive(ETA_NUM - trunc_error):
                raise ArithmeticError(f"E=50 remainder exceeds ETA_NUM for M={nmax}.")
            hypotheses = verify_taylor_remainder_hypotheses(x, t0, nmax)
            evaluator = FastTaylor.build(x, nmax)
            formula_check = verify_taylor_formula(evaluator, trunc_error, t0_text)
            dz_analytic, _ = derivative_bounds_rectangle(x, y0, tlo, thi, nmax)
            dz_gp = arb_gp(summary["Dz_global"])
            # GP's Dz value guides mesh selection.  The certificate below
            # recomputes the spatial radius and every moving-time derivative
            # bound independently with Arb, then checks all endpoint and
            # interval margins on that mesh.  Thus failure of the GP number
            # itself to enclose the Arb ball is diagnostic; certification
            # still requires every independently recomputed Arb margin to be
            # strictly positive.
            gp_dz_encloses_arb = strictly_positive(dz_gp - dz_analytic)
            spatial_radius = dz_analytic / (2 * nseg)
            eab = error_ab_cell(x, y0, tlo, thi, nmax)
            times = [arb_gp(row["t"]) for row in rows]
            if not strictly_positive(arb("1e-70") - abs(times[0] - tlo)):
                raise ValueError(f"M={nmax} first time does not equal its active start.")
            if not strictly_positive(arb("1e-70") - abs(times[-1] - thi)):
                raise ValueError(f"M={nmax} last time does not equal its active end.")
            for j in range(1, len(times)):
                if not strictly_positive(times[j] - times[j - 1]):
                    raise ValueError(f"M={nmax} time nodes are not increasing.")

            min_endpoint: arb | None = None
            min_interval: arb | None = None
            for j, row in enumerate(rows):
                t = times[j]
                xm = 4 * pi * nmax**2 / M_CHAR - pi * t / 4
                xmp1 = 4 * pi * (nmax + 1) ** 2 / M_CHAR - pi * t / 4
                xleft = max_ball(x, xm)
                xright = min_ball(x + width, xmp1)
                gp_left = arb_gp(row["xleft"])
                gp_right = arb_gp(row["xright"])
                if not strictly_positive(endpoint_slack - abs(gp_left - xleft)):
                    raise ValueError(f"M={nmax}, node {j}: GP left edge differs from x_M(t).")
                if not strictly_positive(endpoint_slack - abs(gp_right - xright)):
                    raise ValueError(f"M={nmax}, node {j}: GP right edge differs from x_(M+1)(t).")

                ylow = y0 if GEOMETRY == "fixed_box" else (y0**2 + 2 * (t0 - t)).sqrt()
                yhigh = D_CAP if GEOMETRY == "fixed_box" else (D_CAP**2 - 2 * t).sqrt()
                points = polygon_points_interval(xleft, xright, ylow, yhigh, nseg)
                minmod, winding, maxinc = polygon_certificate(
                    evaluator, row["t"], points, trunc_error
                )
                gp_minmod = arb_gp(row["min_abs_f"])
                if not strictly_positive(gp_minmod + ETA_NUM - minmod + arb("1e-55")):
                    raise ArithmeticError(f"GP/Arb sampled modulus mismatch for M={nmax}, node {j}.")
                ec = error_c_uniform_y(x, ylow, t)
                endpoint_margin = minmod - spatial_radius - ETA_NUM - eab - ec
                if not strictly_positive(endpoint_margin):
                    raise ArithmeticError(f"Nonpositive endpoint margin for M={nmax}, node {j}.")

                if j + 1 < len(rows):
                    dt = times[j + 1] - t
                    # The full-stripe Dz bound above is used for the spatial
                    # mesh radius.  For motion between these two time nodes,
                    # recompute both derivatives on this interval, as GP does;
                    # using the full-stripe Dz here needlessly inflates the
                    # path-speed term and can destroy a valid interval margin.
                    dz_interval, dt_function = derivative_bounds_rectangle(
                        x, y0, t, times[j + 1], nmax
                    )
                    ylow_next = (y0 if GEOMETRY == "fixed_box" else
                                 (y0**2 + 2 * (t0 - times[j + 1])).sqrt())
                    yhigh_next = (D_CAP if GEOMETRY == "fixed_box" else
                                  (D_CAP**2 - 2 * times[j + 1]).sqrt())
                    # Both moving ordinates decrease with t, so their speeds
                    # 1/y increase.  The right endpoint bounds the full slab.
                    vertical_speed = (arb(0) if GEOMETRY == "fixed_box" else
                                      max_ball(1 / ylow_next, 1 / yhigh_next))
                    dt_path = dt_function + (pi / 4 + vertical_speed) * dz_interval
                    # On the whole time slab, the lower y-edge decreases.
                    # Since e_C decreases with y and with t separately, use
                    # its smallest y and earliest time on that slab, as GP does.
                    ec_interval = error_c_uniform_y(x, ylow_next, t)
                    interval_margin = (
                        minmod - spatial_radius - ETA_NUM - eab
                        - ec_interval - dt_path * dt
                    )
                    if not strictly_positive(interval_margin):
                        raise ArithmeticError(f"Nonpositive moving-boundary margin for M={nmax}, interval {j}.")
                    ec_report = ec_interval
                else:
                    dt = arb(0)
                    dt_function = arb(0)
                    dt_path = arb(0)
                    interval_margin = endpoint_margin
                    ec_report = ec

                min_endpoint = endpoint_margin if min_endpoint is None else arb_min([min_endpoint, endpoint_margin])
                if j + 1 < len(rows):
                    min_interval = interval_margin if min_interval is None else arb_min([min_interval, interval_margin])
                max_abs_winding = arb_max([max_abs_winding, winding.abs_upper()])
                max_increment = arb_max([max_increment, maxinc])
                writer.writerow([
                    nmax, j, row["t"], fmt(xleft), fmt(xright), fmt(minmod),
                    fmt(winding), fmt(maxinc), fmt(spatial_radius), fmt(eab), fmt(ec_report),
                    fmt(dt_function), fmt(dt_path), fmt(dt), fmt(endpoint_margin),
                    fmt(interval_margin),
                ])
            total_nodes += len(rows)
            cell_report = {
                "M": nmax,
                "active_time_start": fmt(tlo),
                "active_time_end": fmt(thi),
                "nodes": len(rows),
                "Nseg": nseg,
                "E50_remainder_upper": fmt(trunc_error),
                "E50_hypotheses": hypotheses,
                "direct_finite_sum_cross_check": formula_check,
                "Dz_upper_recomputed_with_Arb": fmt(dz_analytic),
                "GP_Dz_encloses_Arb_diagnostic": gp_dz_encloses_arb,
                "GP_Dz_minus_Arb_Dz": fmt(dz_gp - dz_analytic),
                "eAB_upper": fmt(eab),
                "minimum_endpoint_margin_lower": fmt(min_endpoint),
                "minimum_moving_time_interval_margin_lower": fmt(min_interval),
            }
            cell_reports.append(cell_report)
            min_endpoint_all = min_endpoint if min_endpoint_all is None else arb_min([min_endpoint_all, min_endpoint])
            if min_interval is not None:
                min_interval_all = min_interval if min_interval_all is None else arb_min([min_interval_all, min_interval])
            print(
                f"Arb region (a), M={nmax}: {len(rows)} nodes, "
                f"minimum interval margin={min_interval}"
            )

    return {
        "geometry_mode": GEOMETRY,
        "active_M_stripes": sorted(by_m),
        "number_of_active_M_stripes": len(by_m),
        "total_time_nodes": total_nodes,
        "cells": cell_reports,
        "minimum_endpoint_margin_lower": fmt(min_endpoint_all),
        "minimum_moving_time_interval_margin_lower": fmt(min_interval_all),
        "maximum_winding_interval_abs_upper": fmt(max_abs_winding),
        "maximum_argument_increment_upper": fmt(max_increment),
        "all_polygon_windings_isolate_zero": True,
        "all_endpoint_and_moving_time_margins_positive": True,
        "moving_boundary_speed_bound": ("pi/4; fixed vertical bounds" if GEOMETRY == "fixed_box" else
                                        "pi/4 + max(1/y_lower(t_right),1/y_upper(t_right)); endpoint bound included as Dt + speed*Dz"),
        "csv_certificate": str(outpath),
    }

def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--boundary-only", action="store_true", help="skip the separate left-edge mesh")
    parser.add_argument("--left-only", action="store_true", help="skip the full region-(a) time mesh")
    parser.add_argument("--left-segments", type=int,
                        help="generate an independent uniform left-edge mesh; with --left-only, no GP files are needed")
    parser.add_argument("--full-left-only", action="store_true",
                        help="certify y0 <= y <= D_cap for region (b), preserving the existing region-(a) report")
    args = parser.parse_args()
    if sum((args.boundary_only, args.left_only, args.full_left_only)) > 1:
        parser.error("Choose only one of --boundary-only, --left-only, --full-left-only.")
    if args.left_segments is not None and args.left_segments < 1:
        parser.error("--left-segments must be positive.")

    ctx.prec = PRECISION_BITS
    CERT_DIR.mkdir(parents=True, exist_ok=True)
    x = arb(X_TEXT)
    y0 = arb(Y0_TEXT)
    t0 = arb(T0_TEXT)
    if not (bool(t0 > 0) and bool(y0 > 0) and bool(D_CAP**2-y0**2-2*t0 > 0)):
        raise ArithmeticError(
            "The D-strip moving barrier requires t0>0, y0>0 and y0^2+2t0<D_cap^2."
        )
    trunc_error = e50_truncation_bound()
    taylor_hypotheses = verify_taylor_remainder_hypotheses(x, t0, M)
    gamma_bound = (arb("0.002") + arb(M_CHAR).log() / 3800).exp()
    if not strictly_positive(arb("3e-10") - trunc_error):
        raise ArithmeticError(f"Global E=50 remainder is not below 3e-10: {trunc_error}")
    if not strictly_positive(arb(2) - gamma_bound):
        raise ArithmeticError(f"The global |gamma|<2 estimate failed: {gamma_bound}")
    if not strictly_positive(ETA_NUM - trunc_error):
        raise ArithmeticError("The E=50 truncation allowance exceeds ETA_NUM.")

    delta_left = (M_CHAR * x / (4 * arb.pi())).sqrt()
    delta_right = (
        M_CHAR * (x + (D_CAP**2 - y0**2).sqrt() + arb.pi() * t0 / 4)
        / (4 * arb.pi())
    ).sqrt()
    if args.left_only:
        expected_edge_M = math.floor(
            math.sqrt(M_CHAR * (float(X_TEXT) + math.pi * float(Fraction(T0_TEXT)) / 4)
                      / (4 * math.pi))
        )
        if M != expected_edge_M:
            raise ArithmeticError(f"Left-edge M override {M} does not match M(X,t0)={expected_edge_M}.")
    print(f"Arb precision: {PRECISION_BITS} bits")
    print(f"Global E=50 Taylor remainder upper bound: {trunc_error}")
    print(f"ETA_NUM allowance: {ETA_NUM}; E=50 remainder is smaller: {strictly_positive(ETA_NUM-trunc_error)}")
    print(f"Building the E=50 Arb coefficient table for M={M}...")
    evaluator = FastTaylor.build(x)
    formula_check = verify_taylor_formula(evaluator, trunc_error, T0_TEXT)
    print("Direct finite-sum cross-check passed:", formula_check["max_direct_arb_discrepancy_upper"])

    if args.full_left_only:
        target = CERT_DIR / f"left_edge_full_{TAG}.json"
        report = {"status": "in progress", "m": M_CHAR, "d": D_CHAR,
                  "X": X_TEXT, "y0": Y0_TEXT, "t0": T0_TEXT, "M": M,
                  "arithmetic": "Arb/Acb, 256-bit precision",
                  "E50_remainder_hypotheses": taylor_hypotheses,
                  "direct_finite_sum_cross_check": formula_check}
        target.write_text(json.dumps(report, indent=2) + "\n")
        delta = (M_CHAR * (x + arb.pi() * t0 / 4) / (4 * arb.pi())).sqrt()
        if not (bool(delta >= M) and bool(delta < M + 1)):
            raise ArithmeticError("The full left-edge truncation is not certified as M(X,t0).")
        dz, _ = derivative_bounds_rectangle(x, y0, t0, t0, M)
        nseg = args.left_segments or max(64, math.ceil(float((dz * (D_CAP-y0) / arb("0.02")).upper())) + 1)
        report["left_edge"] = verify_left_edge(evaluator, trunc_error, x, y0, T0_TEXT, nseg)
        report["status"] = "passed"
        target.write_text(json.dumps(report, indent=2) + "\n")
        print("Full-height left edge:", report["left_edge"]["L_a_lower_bound"],
              "phase:", report["left_edge"]["psi_a_upper_bound_radians"])
        print("Full left-edge certificate:", target)
        return

    report: dict[str, object] = {
        "status": "in progress",
        "arithmetic": "python-flint Arb/Acb ball arithmetic, 256-bit precision",
        "m": M_CHAR,
        "d": D_CHAR,
        "X": X_TEXT,
        "y0": Y0_TEXT,
        "t0": T0_TEXT,
        "M": M,
        "Taylor_terms": E_TERMS,
        "global_E50_remainder_upper": fmt(trunc_error),
        "eta_num": fmt(ETA_NUM),
        "E50_remainder_below_eta_num": True,
        "E50_remainder_hypotheses": taylor_hypotheses,
        "M_varies_on_region_a": bool(math.floor(float(delta_left.mid())) != math.floor(float(delta_right.mid()))),
        "direct_finite_sum_cross_check": formula_check,
        "scope": ("independent left-edge evaluation data only; this does not certify the zero-free inequality"
                  if args.left_only else
                  "region (a) boundary mesh and left edge only; region (b)/(c) and no-Siegel-zero hypothesis are not certified here"),
    }
    (CERT_DIR / f"certificate_{TAG}.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    if not args.left_only:
        report["region_a"] = verify_boundary(x, y0, T0_TEXT)
        (CERT_DIR / f"certificate_{TAG}.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    if not args.boundary_only:
        report["left_edge"] = verify_left_edge(
            evaluator, trunc_error, x, y0, T0_TEXT, args.left_segments
        )
        report["left_edge"]["zero_free_inequality_certified"] = strictly_positive(
            arb(report["left_edge"]["left_edge_minimum_margin_lower"])
        )
        (CERT_DIR / f"certificate_{TAG}.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    if "region_a" in report:
        report["status"] = "passed"
    elif "left_edge" in report:
        report["status"] = "left-edge data only"
    else:
        report["status"] = "no checks requested"
    (CERT_DIR / f"certificate_{TAG}.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Certificate report: {CERT_DIR / f'certificate_{TAG}.json'}")
    print(f"Status: {report['status']}")


if __name__ == "__main__":
    main()
