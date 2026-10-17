#!/usr/bin/env python3
"""Regenerate the manuscript's m=4 diagnostic figures from PARI/GP output."""
from __future__ import annotations
import csv
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "output" / "m4_manuscript_refresh"
IMG = Path("/Users/vicentesalinas/Desktop/Polymath/UPPER_BOUND_ON_THE_L_DIRICHLET_DE_BRUIJN_NEWMANN_CONSTANT-2/img")
TAG = "m4_d-4"
XSTAR = 49_999_509.074627399444580

plt.rcParams.update({
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8,
    "figure.dpi": 120,
    "savefig.dpi": 260,
})


def first_primes(n: int) -> list[int]:
    primes: list[int] = []
    k = 2
    while len(primes) < n:
        if all(k % p for p in primes if p * p <= k):
            primes.append(k)
        k += 1
    return primes


def chi_minus4(p: int) -> int:
    if p == 2:
        return 0
    return 1 if p % 4 == 1 else -1


def euler_abs(xs: np.ndarray, r: int) -> np.ndarray:
    ps = np.asarray(first_primes(r), dtype=float)
    cs = np.asarray([chi_minus4(int(p)) for p in ps], dtype=float)
    keep = cs != 0
    ps, cs = ps[keep], cs[keep]
    phase = np.outer(np.asarray(xs, dtype=float), np.log(ps) / 2)
    q = 1 - 2 * cs[None, :] * np.cos(phase) / ps[None, :] + 1 / ps[None, :]**2
    return np.exp(-0.5 * np.log(q).sum(axis=1))


def save(fig: plt.Figure, stem: str) -> None:
    IMG.mkdir(parents=True, exist_ok=True)
    for ext in ("png", "pdf"):
        fig.savefig(IMG / f"{stem}.{ext}", bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {IMG / (stem + '.png')}")


def plot_euler() -> None:
    lo, hi = 49_998_775.0, 50_000_000.0
    xs = np.linspace(lo, hi, 2501)
    colors = {3: "#555555", 5: "#198754", 7: "#d28e00", 20: "#2457a7"}
    fig, (ax0, ax1) = plt.subplots(2, 1, figsize=(9.0, 6.8), constrained_layout=True)
    for r in (3, 5, 7, 20):
        ys = euler_abs(xs, r)
        ax0.plot(xs, ys, color=colors[r], lw=0.9, label=fr"$r={r}$")
        local = np.abs(xs - XSTAR) <= 15
        ax1.plot(xs[local] - XSTAR, ys[local], color=colors[r], lw=1.1, label=fr"$r={r}$")
    ax0.axvline(XSTAR, color="#c43b32", ls="--", lw=1.0,
                label=fr"candidate $X_4^\star={XSTAR:,.3f}$")
    ax0.set_title(r"Truncated Euler products for the beta character ($m=4$, $d=-4$)")
    ax0.set_xlabel(r"$X$"); ax0.set_ylabel(r"$|\operatorname{ep}_{r}^{L}(X)|$")
    ax0.grid(True, color="0.88", lw=0.55); ax0.legend(ncol=3, frameon=True)
    ax1.axvline(0, color="#c43b32", ls="--", lw=1.0)
    ax1.set_title("Local comparison near the selected candidate")
    ax1.set_xlabel(r"$X-X_4^\star$"); ax1.set_ylabel(r"$|\operatorname{ep}_{r}^{L}(X)|$")
    ax1.grid(True, color="0.88", lw=0.55); ax1.legend(ncol=4, frameon=True)
    save(fig, "Euler_Product_Comparison_L4")


def parse_number(value: str) -> float:
    return float(value.replace(" E", "e").replace("E", "e"))


def read_csv(path: Path) -> list[dict[str, str]]:
    with path.open(newline="", encoding="utf-8") as f:
        rows = list(csv.DictReader(f))
    if not rows:
        raise ValueError(f"No rows in {path}")
    return rows


def plot_comparison(fig_number: int, y: float, t: float) -> None:
    data_dir = OUT / f"riemann_siegel_comparison_{TAG}"
    panels = [read_csv(data_dir / f"figure{fig_number}_{TAG}_{part}.csv") for part in ("small", "large")]
    fig, axes = plt.subplots(1, 2, figsize=(12.2, 4.6), constrained_layout=True)
    fig.suptitle(fr"Riemann--Siegel approximation for $m=4$, $d=-4$ ($y={y:g},\ t={t:g}$)", fontsize=13)
    titles = (r"$1000\leq x\leq1030$", r"$10^6\leq x\leq10^6+30$")
    for ax, rows, title in zip(axes, panels, titles):
        x = np.asarray([parse_number(q["x"]) for q in rows])
        fa = np.asarray([parse_number(q["ft_abs"]) for q in rows])
        ha = np.asarray([parse_number(q["Ht_over_Bt_abs"]) for q in rows])
        ix = np.argsort(x); x, fa, ha = x[ix], fa[ix], ha[ix]
        ax.plot(x, ha, color="#202020", lw=1.35, marker="+" if x[0] > 10_000 else None,
                ms=5, label=r"$|H_t^L(x+iy)|/|B_t^L(x+iy)|$")
        ax.plot(x, fa, color="#777777", ls=":", lw=1.9, label=r"$|f_t^L(x+iy)|$")
        ax.set_title(title); ax.set_xlabel(r"$x$"); ax.set_ylabel("Absolute value")
        ax.grid(True, color="0.87", lw=0.55); ax.legend(frameon=True, fontsize=8)
    save(fig, f"Fig{fig_number}_Replication_Lm_4")


def plot_errors() -> None:
    path = OUT / "gp_region_a_full_boundary_time" / "error_scan_m4_d-4.csv"
    rows = read_csv(path)
    x = np.asarray([parse_number(q["x"]) for q in rows])
    lx = np.asarray([parse_number(q["log10x"]) for q in rows])
    residual = np.asarray([parse_number(q["residual_H_over_B_minus_f"]) for q in rows])
    ea = np.asarray([parse_number(q["e_A"]) for q in rows])
    eb = np.asarray([parse_number(q["e_B"]) for q in rows])
    ec = np.asarray([parse_number(q["e_C0"]) for q in rows])
    total = np.asarray([parse_number(q["e_total"]) for q in rows])
    fig, ax = plt.subplots(figsize=(8.2, 4.8), constrained_layout=True)
    ax.step(lx, total, where="mid", color="#cf3f3f", lw=1.6,
            label=r"$e_A+e_B+e_{C,0}$")
    ax.plot(lx, residual, "o-", color="#2457a7", ms=3.5, lw=1.0,
            label=r"sampled $|H_t^L/B_t^L-f_t^L|$")
    ax.set_yscale("log"); ax.set_xlabel(r"$\log_{10}x$"); ax.set_ylabel("Error")
    ax.set_title(r"Riemann--Siegel residual and error bound ($m=4$, $y_0=0.13$, $t_0=0.25155$)")
    ax.grid(True, which="both", color="0.88", lw=0.5); ax.legend()
    save(fig, "Riemann_Siegel_Residual_vs_Error_Bound_L4")

    fig, axes = plt.subplots(2, 1, figsize=(8.2, 6.1), sharex=True, constrained_layout=True)
    axes[0].step(lx, ea, where="mid", color="#2457a7", label=r"$e_A$")
    axes[0].step(lx, eb, where="mid", color="#d28e00", label=r"$e_B$")
    axes[0].set_title("Finite-sum error terms")
    axes[0].set_ylabel("Error bound"); axes[0].set_yscale("log")
    axes[0].grid(True, which="both", color="0.88", lw=0.5); axes[0].legend()
    axes[1].step(lx, ec, where="mid", color="#198754", label=r"$e_{C,0}$")
    axes[1].set_title("Integral-remainder error term")
    axes[1].set_xlabel(r"$\log_{10}x$"); axes[1].set_ylabel("Error bound"); axes[1].set_yscale("log")
    axes[1].grid(True, which="both", color="0.88", lw=0.5); axes[1].legend()
    fig.suptitle(r"Riemann--Siegel error components ($m=4$, $y_0=0.13$, $t_0=0.25155$)", fontsize=12)
    save(fig, "Riemann_Siegel_Error_Components_L4")


def main() -> None:
    plot_euler()
    plot_comparison(5, 0.9, 0.1)
    plot_comparison(6, 0.0, 0.3)
    plot_errors()

if __name__ == "__main__":
    main()
