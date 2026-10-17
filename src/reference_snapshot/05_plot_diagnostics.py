#!/usr/bin/env python3
"""Create overview figures for the candidate selected in selected_candidate.json.

This program is for visualization. The finite sums are evaluated in ordinary
double precision and none of its plots is a numerical proof certificate.
Requires NumPy and Matplotlib.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


HERE = Path(__file__).resolve().parent
OUT = HERE / "output"
FIGURES = OUT / "figures"
CONFIG_PATH = HERE / "output" / "selected_candidate.json"
if not CONFIG_PATH.exists():
    raise SystemExit("Run 03_export_gp_config.py first to select an (m,d,t0,y0,X) row.")
CONFIG = read_summary(CONFIG_PATH) if "read_summary" in globals() else json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
M = int(CONFIG["m"])
D = int(CONFIG["d"])
PHI_M = __import__("quadratic_characters").euler_phi(M)
PARITY = 0 if D > 0 else 1
TAG = f"m{M}_d{D}"
FIGURES = OUT / f"figures_{TAG}"
PI = math.pi
LOOKUP = np.zeros(M, dtype=np.int8)
if M > 1:
    LOOKUP[1:] = __import__("quadratic_characters").character_values(D, M - 1)


def read_summary(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def chi(values):
    residues = np.asarray(values, dtype=np.int64) % M
    return LOOKUP[residues]


def first_primes(count: int) -> np.ndarray:
    """Return the first ``count`` primes for the truncated Euler products."""
    primes = []
    candidate = 2
    while len(primes) < count:
        if all(candidate % p for p in primes if p * p <= candidate):
            primes.append(candidate)
        candidate += 1
    return np.asarray(primes, dtype=np.int64)


def euler_product_abs(xs: np.ndarray, prime_count: int) -> np.ndarray:
    """Compute |ep_r^L(X)| for the first r prime factors, stably in logs."""
    primes = first_primes(prime_count)
    charvals = chi(primes)
    keep = charvals != 0  # omit Euler factors at primes dividing the conductor
    primes, charvals = primes[keep], charvals[keep]
    phase = np.outer(np.asarray(xs, dtype=float), np.log(primes) / 2.0)
    factors_squared = (1.0 - 2.0 * charvals[None, :] * np.cos(phase)
                       / primes[None, :] + 1.0 / primes[None, :]**2)
    return np.exp(-0.5 * np.sum(np.log(factors_squared), axis=1))


def alpha(s):
    return 0.5 * np.log(M * (s + PARITY) / (2.0 * PI)) - 1.0 / (2.0 * (s + PARITY))


def log_m0(s):
    u = s + PARITY
    return (0.5 * u * np.log(M / PI) + 0.5 * np.log(2.0 * PI)
            + 0.5 * (u - 1.0) * np.log(u / 2.0) - 0.5 * u)


def log_mt(s, t):
    a = alpha(s)
    return log_m0(s) + (t / 4.0) * a * a


def f_values(x: float, y_values: np.ndarray, t: float, truncation: int,
             chunk_size: int = 48) -> np.ndarray:
    """Direct double-precision evaluation of the finite main term f_t^L."""
    n = np.arange(1, truncation + 1, dtype=float)
    logn = np.log(n)
    weights = chi(n.astype(np.int64)) * np.exp((t / 4.0) * logn**2)
    result = np.empty(len(y_values), dtype=np.complex128)
    for start in range(0, len(y_values), chunk_size):
        stop = min(len(y_values), start + chunk_size)
        y = y_values[start:stop]
        splus = (1.0 + y - 1j * x) / 2.0
        sminus = (1.0 - y + 1j * x) / 2.0
        splus_star = splus + (t / 2.0) * alpha(splus)
        sminus_star = sminus + (t / 2.0) * alpha(sminus)
        gamma = np.exp(log_mt(sminus, t) - log_mt(splus, t))
        plus = np.sum(weights[None, :] * np.exp(-splus_star[:, None] * logn), axis=1)
        minus = np.sum(weights[None, :] * np.exp(-sminus_star[:, None] * logn), axis=1)
        result[start:stop] = plus + gamma * minus
    return result


def error_bounds(x: float, y: float, t: float) -> tuple[float, float, float]:
    """Implement the explicit e_A, e_B and e_C majorants in Section 4."""
    q = M * x / (4.0 * PI)
    ell = math.log(q)
    delta = math.sqrt(M * (x + PI * t / 4.0) / (4.0 * PI))
    truncation = math.floor(delta)
    n = np.arange(1, truncation + 1, dtype=float)
    logn = np.log(n)
    sigma_plus = ((1.0 + y) / 2.0 + (t / 4.0) * ell
                  - ((3.0 + y) * t) / (2.0 * x * x))
    b_n = np.exp((t / 4.0) * logn**2)
    L_n = ell - 2.0 * logn
    eta = np.expm1(((t * t / 16.0) * L_n**2 + math.log(M) / 2250.0 + 1.3)
                   / (x - 2.5))
    base = b_n * np.exp(-sigma_plus * logn) * eta
    a_m = 0.002 + math.log(M) / 3800.0
    gamma_bound = math.exp(a_m * y - y * ell / 2.0)
    kappa_bound = t * y / (2.0 * (x - 2.0))
    e_b = float(np.sum(base))
    e_a = gamma_bound * truncation**kappa_bound * float(np.sum(np.exp(y * logn) * base))

    t_prime = x / 2.0 + PI * t / 8.0
    d0 = x / 2.0 - 1.25
    v = math.sqrt(t_prime / 7.49) - 1.5
    k_factor = math.exp((0.25 * math.sqrt(ell**2 + PI**2 / 4.0) + 1.54) / (x - 2.5))
    lambda_plus = (12.0 * ((1.0 + y) / 2.0)**2 + 13.0) / (24.0 * d0)
    lambda_minus = (12.0 * ((1.0 - y) / 2.0)**2 + 13.0) / (24.0 * d0)
    phase_sum = (27.0 / 4.0) * (3.0**y + 3.0**(-y))
    phase_sum += 5.0 / (4.0 * math.sqrt(2.0)) * (2.0**(y / 2.0) + 2.0**(-y / 2.0))
    b_star = 3.33 * math.sqrt(M)
    e_c = (k_factor * (M * t_prime / (2.0 * PI))**(-(1.0 + y) / 4.0)
           * math.exp(-t * ell**2 / 16.0)
           * (b_star * (math.exp(lambda_plus) + math.exp(lambda_minus))
              + 2.0 * PHI_M / (5.0 * v) * math.exp(2.0 / d0) * phase_sum))
    return e_a, e_b, e_c


def save_figure(fig, stem: str) -> None:
    FIGURES.mkdir(parents=True, exist_ok=True)
    for extension in ("png", "pdf", "svg"):
        fig.savefig(FIGURES / f"{stem}.{extension}", bbox_inches="tight", dpi=240)
    plt.close(fig)


def plot_euler(x_star: float) -> None:
    A = 7.5 if PARITY == 0 else 3.75
    h = max(1.0e8 / M, 200.0 + A * 1.0e7 / M)
    width = 100.0 + 4500.0 / M
    xlo, xhi = 2.0 * h - width, 2.0 * h
    xs = np.linspace(xlo, xhi, max(2001, int(math.ceil(width / 0.5)) + 1))
    fig, axes = plt.subplots(2, 1, figsize=(9.0, 7.0), constrained_layout=True)
    colors = {3: "#555555", 5: "#198754", 7: "#d28e00", 20: "#2457a7"}
    products = {}
    for r in (3, 5, 7, 20):
        products[r] = euler_product_abs(xs, r)
        axes[0].plot(xs, products[r], color=colors[r], lw=0.9, label=fr"$r={r}$")
    axes[0].axvline(x_star, color="#c43b32", ls="--", lw=1.0,
                    label=fr"candidate $X^*={x_star:.3f}$")
    axes[0].set_title(fr"Truncated Euler products for $(d/n)$, $m={M}$, $d={D}$")
    axes[0].set_xlabel(r"$X$")
    axes[0].set_ylabel(r"$|\mathrm{ep}_{r}^L(X)|$")
    axes[0].legend(ncol=3)
    axes[0].grid(True, color="0.88", lw=0.55)
    mask = np.abs(xs - x_star) <= min(15.0, (xhi - xlo) / 2)
    for r in (3, 5, 7, 20):
        axes[1].plot(xs[mask] - x_star, products[r][mask], color=colors[r], lw=1.1,
                     label=fr"$r={r}$")
    axes[1].axvline(0.0, color="#c43b32", ls="--", lw=1.0)
    axes[1].set_title("Local comparison near the selected candidate")
    axes[1].set_xlabel(r"$X-X^*$")
    axes[1].set_ylabel(r"$|\mathrm{ep}_{r}^L(X)|$")
    axes[1].grid(True, color="0.88", lw=0.55)
    axes[1].legend(ncol=4)
    save_figure(fig, f"euler_product_{TAG}")


def plot_left_edge(x_star: float, y0: float, t0: float, truncation: int) -> None:
    ys = np.linspace(y0, 1.0, 401)
    f0 = f_values(x_star, ys, 0.0, truncation)
    ft = f_values(x_star, ys, t0, truncation)
    fig, axes = plt.subplots(1, 2, figsize=(10.2, 4.3), constrained_layout=True)
    for ax, fn, field, title in [
        (axes[0], abs, "modulus", "Modulus along the left edge"),
        (axes[1], np.angle, "argument (radians)", "Principal argument along the left edge"),
    ]:
        ax.plot(ys, fn(f0), color="#343a40", lw=1.35, label=r"$f_0^L(X^*+iy)$")
        ax.plot(ys, fn(ft), color="#087f8c", lw=1.35, ls="--",
                label=fr"$f_{{t_0}}^L(X^*+iy)$, $t_0={t0:g}$")
        if field == "modulus":
            ax.axhline(1.0, color="0.45", ls=":", lw=0.9)
        ax.set_title(title)
        ax.set_xlabel(r"$y$")
        ax.set_ylabel(r"$|f|$" if field == "modulus" else r"$\arg f$")
        ax.grid(True, color="0.88", lw=0.55)
        ax.legend(fontsize=8)
    save_figure(fig, f"left_edge_f0_ft0_{TAG}")
    np.savetxt(FIGURES / f"left_edge_f0_ft0_{TAG}.csv",
               np.column_stack((ys, f0.real, f0.imag, abs(f0), np.angle(f0),
                                ft.real, ft.imag, abs(ft), np.angle(ft))),
               delimiter=",", header="y,Re_f0,Im_f0,abs_f0,arg_f0,Re_ft0,Im_ft0,abs_ft0,arg_ft0",
               comments="")


def plot_errors(x_star: float, y0: float, t0: float) -> None:
    xs = np.geomspace(max(480.0, x_star), 10.0 * x_star, 120)
    values = np.asarray([error_bounds(float(x), y0, t0) for x in xs])
    fig, axes = plt.subplots(1, 2, figsize=(10.4, 4.4), constrained_layout=True)
    axes[0].step(np.log10(xs), values[:, 0], where="post", color="#202020", lw=1.25,
                 label=r"$e_A$")
    axes[0].step(np.log10(xs), values[:, 1], where="post", color="#888888", lw=1.25,
                 label=r"$e_B$")
    axes[0].set_yscale("log")
    axes[0].set_title(r"Finite-sum errors, $y=y_0$, $t=t_0$")
    axes[0].set_xlabel(r"$\log_{10}x$")
    axes[0].set_ylabel("Upper bound")
    axes[0].legend()
    axes[0].grid(True, which="both", color="0.88", lw=0.55)
    axes[1].step(np.log10(xs), values[:, 2], where="post", color="#202020", lw=1.25,
                 label=r"$e_{C,0}$")
    axes[1].set_yscale("log")
    axes[1].set_title(r"Remainder error, $y=y_0$, $t=t_0$")
    axes[1].set_xlabel(r"$\log_{10}x$")
    axes[1].set_ylabel("Upper bound")
    axes[1].legend()
    axes[1].grid(True, which="both", color="0.88", lw=0.55)
    save_figure(fig, f"error_bounds_{TAG}")
    np.savetxt(FIGURES / f"error_bounds_{TAG}.csv",
               np.column_stack((xs, values)), delimiter=",",
               header="x,e_A,e_B,e_C0", comments="")


def plot_region_coverage(x_star: float, y0: float) -> None:
    delta0 = math.sqrt(1.0 - y0 * y0)
    fig, axes = plt.subplots(1, 2, figsize=(10.0, 4.2), constrained_layout=True)
    ax = axes[0]
    ax.add_patch(plt.Rectangle((0.0, y0), 1.0, 1.0 - y0,
                               facecolor="#dbeafe", edgecolor="#2457a7", alpha=0.8))
    ax.text(0.5, (1.0 + y0) / 2.0,
            "Region (a)\n$X\\leq x\\leq X+1$\n$0\\leq t\\leq t_0$",
            ha="center", va="center")
    ax.set_xlim(-0.18, 1.18)
    ax.set_ylim(y0 - 0.08, 1.08)
    ax.set_xlabel(r"$x-X$ (local scale)")
    ax.set_ylabel(r"$y$")
    ax.set_title("Barrier strip (region a)")
    ax.grid(True, color="0.9", lw=0.5)

    ax = axes[1]
    # X_1 is far to the right, so the b/c axis is schematic and not to scale.
    x_split = 0.76
    ax.axvspan(0.0, x_split, color="#dcfce7", alpha=0.9, label="(b), finite blocks")
    ax.axvspan(x_split, 1.0, color="#ffedd5", alpha=0.95, label="(c), far tail")
    ax.axvline(x_split, color="#b45309", ls="--", lw=1.0)
    ax.text(x_split / 2.0, 0.62,
            "(b)\nfinite $M$-blocks\nat $t=t_0$", ha="center", va="center")
    ax.text((x_split + 1.0) / 2.0, 0.62,
            "(c)\n$M\\geq M_1$\nanalytic tail", ha="center", va="center")
    ax.set_xlim(0.0, 1.0)
    ax.set_ylim(0.0, 1.0)
    ax.set_yticks([])
    ax.set_xticks([0.0, x_split, 1.0],
                  [r"$X+\Delta_0$", r"$X_1$", r"$\infty$"])
    ax.set_title(r"Right-hand cover at $t=t_0$ (schematic; not to scale)")
    ax.text(0.08, 0.07,
            "Region (a) also covers\n[X+Delta0, X+1] here.",
            ha="left", va="bottom", fontsize=8,
            bbox={"facecolor": "white", "edgecolor": "none", "alpha": 0.85})
    ax.legend(loc="upper center", fontsize=8, frameon=True)
    fig.suptitle(fr"$m={M}, d={D}$, $X^*={x_star:.3f}$, $y_0={y0:g}$; $\Delta_0={delta0:.6f}$",
                 fontsize=11)
    save_figure(fig, f"region_coverage_{TAG}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--t0", type=float, default=None)
    parser.add_argument("--y0", type=float, default=None)
    args = parser.parse_args()
    x_star = float(CONFIG["X"])
    t0 = args.t0 if args.t0 is not None else float(CONFIG["t0"])
    y0 = args.y0 if args.y0 is not None else float(CONFIG["y0"])
    truncation = math.floor(math.sqrt(M * (x_star + PI * t0 / 4.0) / (4.0 * PI)))

    plot_euler(x_star)
    plot_left_edge(x_star, y0, t0, truncation)
    plot_errors(x_star, y0, t0)
    plot_region_coverage(x_star, y0)
    print(f"m={M}; d={D}; X candidate={x_star:.15f}; t0={t0:.8f}; y0={y0:.8f}; M0={truncation}")
    print("Saved diagnostic figures in", FIGURES)
    print("All finite sums and plotted errors use ordinary floating point; these are not certificates.")


if __name__ == "__main__":
    main()
