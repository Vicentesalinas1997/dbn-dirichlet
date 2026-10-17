#!/usr/bin/env python3
"""Make plots from the selected PARI/GP region-(a) output.

The complex boundary curves are recomputed from the finite sums in double
precision for visualization. The winding and interval margins are read from
the PARI/GP output. If M varies, the script keeps each clipped M-stripe
separate. The plots are not a replacement for the Arb checks.
"""
from __future__ import print_function

import argparse
import csv
import math
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


CONFIG_PATH = Path(__file__).resolve().parent / "output" / "selected_candidate.json"
if not CONFIG_PATH.exists():
    raise SystemExit("Run 03_export_gp_config.py first.")
CONFIG = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
M_DEFAULT = int(CONFIG["m"])
D_DEFAULT = int(CONFIG["d"])
Y0_DEFAULT = float(CONFIG["y0"])
T0_DEFAULT = float(CONFIG["t0"])
TAG = f"m{M_DEFAULT}_d{D_DEFAULT}"


def parse_gp_float(value):
    cleaned = value.strip().replace(" ", "").replace("E", "e")
    if "/" in cleaned:
        numerator, denominator = cleaned.split("/", 1)
        return float(numerator) / float(denominator)
    return float(cleaned)


def read_csv_rows(path):
    with open(path, "r", newline="") as source:
        raw_rows = list(csv.reader(source))
    if not raw_rows:
        return []

    # PARI/GP's write() appends, so rerunning a check can leave several
    # header/data blocks in one CSV. Parse the last block, whose header may
    # include newer columns (for example eta_num in the summary).
    first_column_headers = {"m", "M", "j", "x"}
    known_columns = {
        "X", "y0", "t0", "M", "cell_t_start", "xleft", "xright", "Dz_global", "log10x",
        "residual_H_over_B_minus_f", "winding_integer", "Re_f",
    }
    header_indices = [
        index for index, row in enumerate(raw_rows)
        if row and row[0].strip() in first_column_headers
        and any(cell.strip() in known_columns for cell in row[1:])
    ]
    if not header_indices:
        raise ValueError("No recognized CSV header in " + str(path))
    header_index = header_indices[-1]
    header = [cell.strip() for cell in raw_rows[header_index]]
    return [
        dict(zip(header, row))
        for row in raw_rows[header_index + 1:]
        if len(row) == len(header) and row != raw_rows[header_index]
    ]


def find_data_dir(explicit):
    if explicit:
        root = Path(explicit).expanduser()
        if (root / f"boundary_time_{TAG}.csv").exists():
            return root
        if (root / "gp_region_a_full_boundary_time" /
                f"boundary_time_{TAG}.csv").exists():
            return root / "gp_region_a_full_boundary_time"
        raise FileNotFoundError("Cannot find the time-series CSV under " + str(root))

    candidates = [
        Path(__file__).resolve().parent / "output" /
        "gp_region_a_full_boundary_time",
    ]
    for folder in candidates:
        if (folder / f"boundary_time_{TAG}.csv").exists():
            return folder
    raise FileNotFoundError(
        f"Cannot find boundary_time_{TAG}.csv. "
        "Pass --data-dir to select the output folder."
    )


def character_values_d(n):
    from quadratic_characters import character_values
    values = np.asarray(n, dtype=np.int64)
    return character_values(D_DEFAULT, int(values.max()))[values - 1]


def alpha_l(s, conductor=5, parity=0):
    u = s + parity
    return 0.5 * np.log(conductor * u / (2.0 * np.pi)) - 1.0 / (2.0 * u)


def log_m_t(s, t, conductor=5, parity=0):
    u = s + parity
    a = alpha_l(s, conductor, parity)
    return (0.5 * u * np.log(conductor / np.pi)
            + 0.5 * np.log(2.0 * np.pi)
            + 0.5 * (u - 1.0) * np.log(u / 2.0)
            - 0.5 * u + (t / 4.0) * a * a)


def f_direct_points(xs, ys, t, conductor, truncation, chunk_size=64):
    """Double-precision direct finite-sum evaluation, for plotting only."""
    xs = np.asarray(xs, dtype=float)
    ys = np.asarray(ys, dtype=float)
    n = np.arange(1, truncation + 1, dtype=float)
    logn = np.log(n)
    chi = character_values_d(n.astype(np.int64))
    weights = chi * np.exp((t / 4.0) * logn * logn)
    parity = 0 if D_DEFAULT > 0 else 1
    values = np.empty(xs.size, dtype=np.complex128)

    for start in range(0, xs.size, chunk_size):
        stop = min(xs.size, start + chunk_size)
        x = xs[start:stop]
        y = ys[start:stop]
        splus = (1.0 + y - 1j * x) / 2.0
        sminus = (1.0 - y + 1j * x) / 2.0
        splus_star = splus + (t / 2.0) * alpha_l(splus, conductor, parity)
        sminus_star = sminus + (t / 2.0) * alpha_l(sminus, conductor, parity)
        gamma = np.exp(log_m_t(sminus, t, conductor, parity)
                       - log_m_t(splus, t, conductor, parity))
        sum_plus = np.sum(
            weights[None, :] * np.exp(-splus_star[:, None] * logn[None, :]),
            axis=1,
        )
        sum_minus = np.sum(
            weights[None, :] * np.exp(-sminus_star[:, None] * logn[None, :]),
            axis=1,
        )
        values[start:stop] = sum_plus + gamma * sum_minus
    return values


def boundary_points(xleft, ybottom, nseg):
    u = np.arange(nseg, dtype=float) / float(nseg)
    xs = np.concatenate((xleft + u,
                         np.full(nseg, xleft + 1.0),
                         xleft + 1.0 - u,
                         np.full(nseg, xleft)))
    ys = np.concatenate((np.full(nseg, ybottom),
                         ybottom + (1.0 - ybottom) * u,
                         np.ones(nseg),
                         1.0 - (1.0 - ybottom) * u))
    return xs, ys


def boundary_points_interval(xleft, xright, ybottom, nseg):
    u = np.arange(nseg, dtype=float) / float(nseg)
    width = xright - xleft
    xs = np.concatenate((xleft + u * width,
                         np.full(nseg, xright),
                         xright - u * width,
                         np.full(nseg, xleft)))
    ys = np.concatenate((np.full(nseg, ybottom),
                         ybottom + (1.0 - ybottom) * u,
                         np.ones(nseg),
                         1.0 - (1.0 - ybottom) * u))
    return xs, ys


def save_figure(fig, folder, stem):
    for extension in ("png", "pdf", "svg"):
        fig.savefig(folder / (stem + "." + extension),
                    bbox_inches="tight", dpi=240)
    plt.close(fig)


def make_contact_sheet(folder, stems):
    fig, axes = plt.subplots(3, 4, figsize=(13.0, 10.0),
                             constrained_layout=True)
    labels = {
        "complex_boundary_t0": r"Boundary image, $t=0$",
        "complex_boundary_final": r"Boundary image, $t=t_0$",
        "minimum_modulus_vs_threshold": "Boundary minimum and criterion",
        "error_bounds_over_time": "Error envelopes",
        "error_residual_vs_total": "Residual and total error bound",
        "error_components": "Separate error components",
        "winding_and_argument_increments": "Winding and argument increments",
        "temporal_mesh_and_evaluation_count": "Temporal mesh and cost",
        "spatial_boundary_mesh": "Spatial boundary mesh",
        "derivative_bounds_vs_samples": "Logarithms of derivative bounds",
    }
    flat_axes = list(axes.flat)
    for ax, stem in zip(flat_axes, stems):
        image = plt.imread(folder / (stem + ".png"))
        ax.imshow(image)
        ax.set_title(labels.get(stem, stem), fontsize=10)
        ax.axis("off")
    for ax in flat_axes[len(stems):]:
        ax.axis("off")
    fig.savefig(folder / f"region_a_{TAG}_contact_sheet.png",
                bbox_inches="tight", dpi=180)
    plt.close(fig)


def plot_complex_boundary(folder, name, t_label, values, nseg):
    closed = np.concatenate((values, values[:1]))
    fig, ax = plt.subplots(figsize=(6.4, 5.4), constrained_layout=True)
    ax.plot(closed.real, closed.imag, color="#1f5a94", lw=0.85,
            label=r"$f_t^L(\partial R_a)$")
    corner_indices = [0, nseg, 2 * nseg, 3 * nseg]
    ax.scatter(values[corner_indices].real, values[corner_indices].imag,
               s=20, marker="o", facecolors="white", edgecolors="#a33b32",
               linewidths=0.9, zorder=3, label="Rectangle corners")
    ax.axhline(0, color="0.45", lw=0.65)
    ax.axvline(0, color="0.45", lw=0.65)
    ax.set_xlabel(r"$\Re f_{%s}^L(z)$" % t_label)
    ax.set_ylabel(r"$\Im f_{%s}^L(z)$" % t_label)
    ax.set_aspect("equal", adjustable="datalim")
    ax.grid(True, color="0.88", lw=0.55)
    ax.legend(loc="best", frameon=True, fontsize=9)
    save_figure(fig, folder, name)


def write_boundary_csv(folder, stem, xs, ys, values):
    path = folder / (stem + ".csv")
    with open(path, "w", newline="") as target:
        writer = csv.writer(target)
        writer.writerow(["j", "x", "y", "Re_f", "Im_f", "abs_f", "arg_f"])
        for j, (x, y, fval) in enumerate(zip(xs, ys, values)):
            writer.writerow([j, "%.17g" % x, "%.17g" % y,
                             "%.17g" % fval.real, "%.17g" % fval.imag,
                             "%.17g" % abs(fval), "%.17g" % np.angle(fval)])
    return path


def read_summary(path):
    rows = read_csv_rows(path)
    if len(rows) != 1:
        raise ValueError("The summary must contain exactly one data row.")
    return rows[0]


def plot_error_scan(folder, scan_path):
    """Plot the PARI/GP heat-integral residual against the three local bounds."""
    rows = read_csv_rows(scan_path)
    if not rows:
        raise ValueError("The exact-error scan CSV is empty.")
    xs = np.asarray([parse_gp_float(row["x"]) for row in rows])
    order = np.argsort(xs)
    xs = xs[order]
    residual = np.asarray([parse_gp_float(row["residual_H_over_B_minus_f"])
                           for row in rows])[order]
    errors = np.column_stack([
        [parse_gp_float(row[key]) for row in rows]
        for key in ("e_A", "e_B", "e_C0")
    ])[order]
    logx = np.log10(xs)
    total = np.sum(errors, axis=1)

    fig, ax = plt.subplots(figsize=(7.4, 4.6), constrained_layout=True)
    ax.step(logx, total, where="post", color="#a33b32", lw=1.2,
            label=r"$e_A+e_B+e_{C,0}$")
    ax.plot(logx, residual, "o-", ms=3.2, lw=0.8, color="#1f5a94",
            label=r"Computed $|H_{t_0}^L/B_{t_0}^L-f_{t_0}^L|$")
    ax.set_yscale("log")
    ax.set_xlabel(r"$\log_{10}x$")
    ax.set_ylabel("Residual / upper bound")
    ax.set_title(r"Heat-integral residual and Riemann--Siegel error bound")
    ax.grid(True, which="both", color="0.88", lw=0.55)
    ax.legend(loc="best", fontsize=9)
    save_figure(fig, folder, "error_residual_vs_total")

    fig, axes = plt.subplots(2, 1, figsize=(7.4, 6.0), sharex=True,
                             constrained_layout=True)
    axes[0].step(logx, errors[:, 0], where="post", color="#1f5a94", lw=1.1,
                 label=r"$e_A$")
    axes[0].step(logx, errors[:, 1], where="post", color="#777777", lw=1.1,
                 label=r"$e_B$")
    axes[0].set_yscale("log")
    axes[0].set_ylabel("Upper bound")
    axes[0].set_title(r"Separate bounds; sampled at $y=y_0$, $t=t_0$")
    axes[0].grid(True, which="both", color="0.88", lw=0.55)
    axes[0].legend(loc="best", fontsize=9)
    axes[1].step(logx, errors[:, 2], where="post", color="#d28e00", lw=1.1,
                 label=r"$e_{C,0}$")
    axes[1].set_yscale("log")
    axes[1].set_xlabel(r"$\log_{10}x$")
    axes[1].set_ylabel("Upper bound")
    axes[1].grid(True, which="both", color="0.88", lw=0.55)
    axes[1].legend(loc="best", fontsize=9)
    save_figure(fig, folder, "error_components")
    return residual, total


def plot_spatial_mesh(folder, xleft, y0, nseg, dz_bound, spatial_radius):
    """Show the full spatial boundary mesh and an enlarged corner detail."""
    xright = xleft + 1.0
    ytop = 1.0
    fig, axes = plt.subplots(1, 2, figsize=(10.0, 4.5), constrained_layout=True)
    ax = axes[0]
    ax.add_patch(plt.Rectangle((xleft, y0), 1.0, ytop-y0, fill=False,
                               edgecolor="#2457a7", lw=1.1))
    # Plot every GP mesh point as a round marker; the sides are concatenated
    # without duplicating corners.
    mesh_x, mesh_y = boundary_points(xleft, y0, nseg)
    ax.plot(mesh_x, mesh_y, "o", ms=1.4, color="#1f5a94", alpha=0.8)
    ax.set_xlim(xleft-0.08, xright+0.08)
    ax.set_ylim(y0-0.07, ytop+0.07)
    ax.set_aspect("equal", adjustable="box")
    ax.set_xlabel(r"$x-X$")
    ax.set_ylabel(r"$y$")
    ax.set_xticks([xleft, xright], ["0", "1"])
    ax.grid(True, color="0.9", lw=0.5)
    ax.set_title("All spatial boundary points")
    full_mesh_note = (fr"$N_{{seg}}={nseg}$ per side; "
                      fr"$4N_{{seg}}={4*nseg}$ points" + "\n"
                      + fr"$D_z={dz_bound:.4g}$; "
                      + fr"$D_z/(2N_{{seg}})={spatial_radius:.4g}$")
    ax.text(0.04, 0.96, full_mesh_note,
            transform=ax.transAxes, ha="left", va="top", fontsize=8,
            bbox={"facecolor": "white", "edgecolor": "0.8", "alpha": 0.9})

    ax = axes[1]
    nzoom = min(10, nseg)
    dx = 1.0 / nseg
    dy = (ytop-y0) / nseg
    zx = np.arange(nzoom+1, dtype=float)
    zy = np.arange(nzoom+1, dtype=float)
    ax.plot(zx, np.zeros_like(zx), "o-", ms=4, lw=0.8,
            color="#1f5a94", label="Bottom edge")
    ax.plot(np.zeros_like(zy), zy, "o-", ms=4, lw=0.8,
            color="#d28e00", label="Left edge")
    ax.set_xlabel(r"Horizontal mesh index ($x-X$ in units of $\Delta x$)")
    ax.set_ylabel(r"Vertical mesh index ($y-y_0$ in units of $\Delta y$)")
    ax.set_title("Spatial mesh near the lower-left corner")
    ax.set_xticks(np.arange(nzoom+1))
    ax.set_yticks(np.arange(nzoom+1))
    ax.set_xlim(-0.4, nzoom+0.4)
    ax.set_ylim(-0.4, nzoom+0.4)
    ax.grid(True, color="0.9", lw=0.5)
    ax.legend(loc="best", fontsize=8)
    local_mesh_note = (fr"$\Delta x=1/N_{{seg}}={dx:.3g}$" + "\n"
                       + fr"$\Delta y=(1-y_0)/N_{{seg}}={dy:.3g}$")
    ax.text(0.04, 0.96, local_mesh_note,
            transform=ax.transAxes, ha="left", va="top", fontsize=8,
            bbox={"facecolor": "white", "edgecolor": "0.8", "alpha": 0.9})
    fig.suptitle("Spatial mesh used in the boundary non-vanishing check")
    save_figure(fig, folder, "spatial_boundary_mesh")


def derivative_bounds_from_lemma(xleft, y0, t, conductor, truncation):
    """Uniform-in-(x,y) derivative bounds from Lemma derivative_bounds_L.

    This mirrors derivative_bounds_rectangle() in 03_region_a.gp, with
    tlo=thi=t.  The bound is uniform on [X,X+1] x [y0,1] and uses the
    theorem's positive-term majorants, not the older integral surrogates.
    """
    n = np.arange(1, truncation + 1, dtype=float)
    logn = np.log(n)
    q = conductor * xleft / (4.0 * np.pi)
    ell = math.log(q)
    a_m = 0.002 + math.log(conductor) / 3800.0
    A = (math.log(conductor * (xleft + 1.0) / (4.0 * np.pi))
         + np.pi / 2.0 + 4.0 / (xleft - 2.0))
    C = 0.5 + t / (4.0 * (xleft - 2.0))
    D = np.pi / 2.0 + 4.0 / (xleft - 2.0)
    if A <= math.log(truncation):
        raise ValueError("The derivative majorant requires A_L > log(M).")

    wplus = np.zeros_like(n)
    wgamma = np.zeros_like(n)
    for y in (y0, 1.0):
        sigma = ((1.0 + y) / 2.0 + (t / 4.0) * ell
                 - ((3.0 + y) * t) / (2.0 * xleft * xleft))
        log_wplus = (t / 4.0) * logn * logn - sigma * logn
        log_wgamma = (a_m * y - y * ell / 2.0
                      + t * y * math.log(truncation) / (2.0 * (xleft - 2.0))
                      + y * logn + (t / 4.0) * logn * logn
                      - sigma * logn)
        wplus = np.maximum(wplus, np.exp(log_wplus))
        wgamma = np.maximum(wgamma, np.exp(log_wgamma))

    dz = np.sum(C * wplus * logn
                + wgamma * (t * logn / (4.0 * (xleft - 2.0)) + C * A))
    dt = np.sum(wplus * logn * (A - logn) / 4.0
                + wgamma * (logn * (A - logn) + (A - np.pi / 2.0) * D) / 4.0)
    return float(dz), float(dt)


def plot_temporal_step_size(folder, t, dt):
    """The fourth manuscript panel: only the adaptive time-step size."""
    valid = dt > 0
    fig, ax = plt.subplots(figsize=(7.0, 3.2), constrained_layout=True)
    ax.step(t[valid], dt[valid], where="post", color="#1f5a94", lw=1.15)
    ax.set_xlabel(r"$t_j$")
    ax.set_ylabel(r"Temporal step $\Delta t_j$")
    ax.grid(True, color="0.88", lw=0.55)
    save_figure(fig, folder, "temporal_step_size")


def plot_mesh_point_evolution(folder, times, dz_bounds):
    """Recreate the old point-count panel using the current lemma bound.

    The historical rule took Nseg=floor(Dz)+1 and used 4*Nseg-4 boundary
    points.  The current full GP certificate fixes one spatial mesh for all
    times; this curve shows the per-time mesh size that the old rule would
    prescribe from the revised, uniform derivative bound.
    """
    nseg = np.floor(dz_bounds).astype(int) + 1
    point_count = 4 * nseg - 4
    with open(folder / f"mesh_point_evolution_{TAG}.csv", "w", newline="") as output:
        writer = csv.writer(output)
        writer.writerow(["t", "D_z_uniform", "Nseg_old_rule", "boundary_points_old_rule"])
        writer.writerows(zip(times, dz_bounds, nseg, point_count))

    fig, ax = plt.subplots(figsize=(7.0, 3.2), constrained_layout=True)
    ax.step(times, point_count, where="post", color="#c43b32", lw=1.25)
    ax.set_xlabel(r"$t$")
    ax.set_ylabel("Boundary points")
    ax.grid(True, color="0.88", lw=0.55)
    ax.text(0.98, 0.96,
            r"$N_{\rm seg}=\lfloor D_z(t)\rfloor+1$; $4N_{\rm seg}-4$ points",
            transform=ax.transAxes, ha="right", va="top", fontsize=8)
    save_figure(fig, folder, "mesh_point_evolution")


def plot_derivative_bounds_over_time(folder, xleft, y0, t0, conductor,
                                     truncation, time_rows):
    """Compare current lemma bounds with sampled finite-difference maxima."""
    # A moderate, uniform time grid keeps this diagnostic reproducible and
    # avoids implying that derivatives were evaluated at every GP time node.
    times = np.linspace(0.0, t0, 41)
    dz_bounds = np.empty_like(times)
    dt_bounds = np.empty_like(times)
    for j, tj in enumerate(times):
        dz_bounds[j], dt_bounds[j] = derivative_bounds_from_lemma(
            xleft, y0, float(tj), conductor, truncation)

    # Sample the boundary at 8 equally spaced points per side. Finite
    # differences are plotted only as diagnostics; the solid curves are the
    # explicit bounds from the manuscript lemma.
    xs, ys = boundary_points(xleft, y0, 8)
    hz, ht = 1.0e-3, 1.0e-5
    fd_dz = np.empty_like(times)
    fd_dt = np.empty_like(times)
    for j, tj in enumerate(times):
        plus = f_direct_points(xs + hz, ys, float(tj), conductor, truncation)
        minus = f_direct_points(xs - hz, ys, float(tj), conductor, truncation)
        fd_dz[j] = np.max(np.abs((plus - minus) / (2.0 * hz)))
        if tj == 0.0:
            f0 = f_direct_points(xs, ys, 0.0, conductor, truncation)
            f1 = f_direct_points(xs, ys, ht, conductor, truncation)
            fd_dt[j] = np.max(np.abs((f1 - f0) / ht))
        elif tj + ht > t0:
            f0 = f_direct_points(xs, ys, float(tj), conductor, truncation)
            f1 = f_direct_points(xs, ys, float(tj - ht), conductor, truncation)
            fd_dt[j] = np.max(np.abs((f0 - f1) / ht))
        else:
            fplus = f_direct_points(xs, ys, float(tj + ht), conductor, truncation)
            fminus = f_direct_points(xs, ys, float(tj - ht), conductor, truncation)
            fd_dt[j] = np.max(np.abs((fplus - fminus) / (2.0 * ht)))

    with open(folder / f"derivative_bounds_over_time_{TAG}.csv", "w", newline="") as output:
        writer = csv.writer(output)
        writer.writerow(["t", "D_z_lemma", "sampled_abs_dz", "D_t_lemma", "sampled_abs_dt"])
        writer.writerows(zip(times, dz_bounds, fd_dz, dt_bounds, fd_dt))

    fig, axes = plt.subplots(2, 1, figsize=(7.0, 5.7), sharex=True,
                             constrained_layout=True)
    for ax, bound, observed, derivative, color in (
        (axes[0], dz_bounds, fd_dz, r"\partial_z", "#1f5a94"),
        (axes[1], dt_bounds, fd_dt, r"\partial_t", "#a33b32"),
    ):
        ax.plot(times, np.log(bound), color="black", lw=1.3,
                label=rf"$\log D_{{{derivative[-1]}}}(t)$, Lemma bound")
        ax.plot(times, np.log(np.maximum(observed, 1e-300)), color=color,
                ls="--", lw=1.1,
                label=rf"Sampled $\log|{derivative} f_t^L|$ (finite difference)")
        ax.set_ylabel("Natural logarithm")
        ax.grid(True, color="0.88", lw=0.55)
        ax.legend(loc="best", fontsize=8)
    axes[1].set_xlabel(r"$t$")
    save_figure(fig, folder, "derivative_bounds_over_time")

    max_ratios = (float(np.max(fd_dz / dz_bounds)),
                  float(np.max(fd_dt / dt_bounds)))
    return max_ratios, times, dz_bounds


def plot_multi_m_outputs(data_dir, figure_dir, summary_rows, time_rows,
                         conductor, y0, t0, side_samples=None):
    """Plot region-(a) output when the truncation index changes.

    Each curve is kept within its fixed-M stripe; no line is drawn across a
    truncation change. These are visualization diagnostics, not certificates.
    """
    summaries = {int(row["M"]): row for row in summary_rows}
    grouped = {}
    for row in time_rows:
        grouped.setdefault(int(row["M"]), []).append(row)
    for rows in grouped.values():
        rows.sort(key=lambda row: int(row["j"]))

    colors = plt.get_cmap("viridis")(np.linspace(0.08, 0.92, max(2, len(grouped))))
    color_by_m = {m: colors[j] for j, m in enumerate(sorted(grouped))}
    eta_num = 1e-8

    # Complex boundary images at the start and end of every active M-cell.
    fig, ax = plt.subplots(figsize=(7.0, 5.8), constrained_layout=True)
    for m in sorted(grouped):
        rows = grouped[m]
        nseg = side_samples or int(summaries[m]["Nseg"])
        for label, row in (("start", rows[0]), ("end", rows[-1])):
            xs, ys = boundary_points_interval(
                parse_gp_float(row["xleft"]), parse_gp_float(row["xright"]),
                y0, nseg)
            vals = f_direct_points(xs, ys, parse_gp_float(row["t"]), conductor, m)
            closed = np.concatenate((vals, vals[:1]))
            ax.plot(closed.real, closed.imag, color=color_by_m[m],
                    lw=0.75, ls="-" if label == "start" else "--",
                    label=fr"$M={m}$, {label}")
    ax.axhline(0, color="0.45", lw=0.6)
    ax.axvline(0, color="0.45", lw=0.6)
    ax.set_xlabel(r"$\Re f_{t,M}^L(z)$")
    ax.set_ylabel(r"$\Im f_{t,M}^L(z)$")
    ax.set_aspect("equal", adjustable="datalim")
    ax.grid(True, color="0.88", lw=0.5)
    ax.legend(loc="best", fontsize=7, ncol=2)
    save_figure(fig, figure_dir, "multi_m_complex_boundaries")

    # Per-cell sampled modulus and the complete endpoint/continuation threshold.
    fig, ax = plt.subplots(figsize=(7.2, 4.6), constrained_layout=True)
    all_mesh_rows = []
    for m in sorted(grouped):
        rows = grouped[m]
        times = np.asarray([parse_gp_float(r["t"]) for r in rows])
        modulus = np.asarray([parse_gp_float(r["min_abs_f"]) for r in rows])
        threshold = np.asarray([
            parse_gp_float(r["eAB_bound"]) + parse_gp_float(r["eC_bound"])
            + parse_gp_float(r["spatial_radius"]) + eta_num
            + parse_gp_float(r["Dt_path_bound"]) * parse_gp_float(r["dt"])
            for r in rows
        ])
        ax.plot(times, modulus, "o-", ms=2.5, lw=0.8, color=color_by_m[m],
                label=fr"$\min|f_{{t,M}}|$, $M={m}$")
        ax.step(times, threshold, where="post", lw=0.85, ls="--",
                color=color_by_m[m], alpha=0.8,
                label=fr"threshold, $M={m}$")
        all_mesh_rows.extend((m, r) for r in rows)
    ax.set_xlabel(r"$t$")
    ax.set_ylabel("Boundary modulus / required threshold")
    ax.grid(True, color="0.88", lw=0.5)
    ax.legend(loc="best", fontsize=7, ncol=2)
    save_figure(fig, figure_dir, "multi_m_minimum_and_threshold")

    # Error components and adaptive time steps remain separate for each M-cell.
    fig, axes = plt.subplots(2, 1, figsize=(7.2, 6.0), sharex=True,
                             constrained_layout=True)
    for m in sorted(grouped):
        rows = grouped[m]
        times = np.asarray([parse_gp_float(r["t"]) for r in rows])
        eab = np.asarray([parse_gp_float(r["eAB_bound"]) for r in rows])
        ec = np.asarray([parse_gp_float(r["eC_bound"]) for r in rows])
        dt = np.asarray([parse_gp_float(r["dt"]) for r in rows])
        axes[0].step(times, eab, where="post", color=color_by_m[m], lw=1.0,
                     label=fr"$e_A+e_B$, $M={m}$")
        axes[0].step(times, ec, where="post", color=color_by_m[m], lw=0.9,
                     ls="--", label=fr"$e_C$, $M={m}$")
        axes[1].step(times, dt, where="post", color=color_by_m[m], lw=1.0,
                     label=fr"$M={m}$")
    axes[0].set_yscale("log")
    axes[0].set_ylabel("Error bound")
    axes[0].grid(True, which="both", color="0.88", lw=0.5)
    axes[0].legend(loc="best", fontsize=7, ncol=2)
    axes[1].set_xlabel(r"$t$")
    axes[1].set_ylabel(r"Adaptive step $\Delta t$")
    axes[1].grid(True, color="0.88", lw=0.5)
    axes[1].legend(loc="best", fontsize=7)
    save_figure(fig, figure_dir, "multi_m_errors_and_time_steps")

    # Show the space-time cover, with each active truncation stripe in its own color.
    fig, ax = plt.subplots(figsize=(7.2, 4.5), constrained_layout=True)
    for m in sorted(grouped):
        rows = grouped[m]
        times = np.asarray([parse_gp_float(r["t"]) for r in rows])
        xlo = np.asarray([parse_gp_float(r["xleft"]) for r in rows])
        xhi = np.asarray([parse_gp_float(r["xright"]) for r in rows])
        ax.fill_between(times, xlo, xhi, color=color_by_m[m], alpha=0.22,
                        step="post", label=fr"$M={m}$ stripe")
        ax.plot(times, xlo, color=color_by_m[m], lw=0.8)
        ax.plot(times, xhi, color=color_by_m[m], lw=0.8)
    ax.set_xlabel(r"$t$")
    ax.set_ylabel(r"Real interval $[x_M(t),x_{M+1}(t)]\cap[X,X+1]$")
    ax.grid(True, color="0.88", lw=0.5)
    ax.legend(loc="best", fontsize=7, ncol=2)
    save_figure(fig, figure_dir, "multi_m_region_a_coverage")

    # Logarithmic derivative bounds from the actual per-cell certificate rows.
    fig, axes = plt.subplots(2, 1, figsize=(7.2, 5.7), sharex=True,
                             constrained_layout=True)
    for m in sorted(grouped):
        rows = grouped[m]
        times = np.asarray([parse_gp_float(r["t"]) for r in rows])
        dz = parse_gp_float(summaries[m]["Dz_global"])
        dtfun = np.asarray([max(parse_gp_float(r["Dt_function_bound"]), 1e-300)
                            for r in rows])
        dtpath = np.asarray([max(parse_gp_float(r["Dt_path_bound"]), 1e-300)
                             for r in rows])
        axes[0].plot(times, np.full_like(times, math.log(dz)),
                     color=color_by_m[m], lw=1.0, label=fr"$M={m}$")
        axes[1].plot(times, np.log(dtfun), color=color_by_m[m], lw=1.0,
                     label=fr"$D_t$, $M={m}$")
        axes[1].plot(times, np.log(dtpath), color=color_by_m[m], lw=0.8,
                     ls="--", label=fr"$D_t+\frac{{\pi}}{{4}}D_z$, $M={m}$")
    axes[0].set_ylabel(r"$\log D_z$")
    axes[1].set_ylabel("Logarithmic time bound")
    axes[1].set_xlabel(r"$t$")
    for ax in axes:
        ax.grid(True, color="0.88", lw=0.5)
        ax.legend(loc="best", fontsize=7, ncol=2)
    save_figure(fig, figure_dir, "multi_m_derivative_bounds")

    # One representative spatial mesh, chosen from the widest sampled stripe.
    m_mesh, mesh_row = max(all_mesh_rows, key=lambda pair:
                           parse_gp_float(pair[1]["xright"])
                           - parse_gp_float(pair[1]["xleft"]))
    nseg = side_samples or int(summaries[m_mesh]["Nseg"])
    xlo = parse_gp_float(mesh_row["xleft"])
    xhi = parse_gp_float(mesh_row["xright"])
    xs, ys = boundary_points_interval(xlo, xhi, y0, nseg)
    fig, ax = plt.subplots(figsize=(7.0, 3.6), constrained_layout=True)
    ax.plot(xs, ys, "o", ms=1.8, color=color_by_m[m_mesh])
    ax.plot([xlo, xhi, xhi, xlo, xlo], [y0, y0, 1, 1, y0],
            color=color_by_m[m_mesh], lw=0.9)
    ax.set_xlabel(r"$x$")
    ax.set_ylabel(r"$y$")
    ax.set_title(fr"Spatial mesh on representative stripe $M={m_mesh}$")
    ax.grid(True, color="0.9", lw=0.5)
    save_figure(fig, figure_dir, "multi_m_spatial_mesh")

    print("Variable-M region-(a) figures saved in:", figure_dir)
    print("Active M-stripes plotted:", ", ".join(str(m) for m in sorted(grouped)))
    print("Plots separate every M-cell; curves are diagnostics, not certificates.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-dir", default=None,
                        help="Folder containing the region-(a) CSV files.")
    parser.add_argument("--side-samples", type=int, default=None,
                        help="Samples per side for complex boundary plots; defaults to GP Nseg.")
    args = parser.parse_args()

    data_dir = find_data_dir(args.data_dir)
    home_output = Path(__file__).resolve().parent / "output"
    left_dir = home_output / "gp_region_a_left_edge"
    left_csv = left_dir / f"left_edge_{TAG}.csv"
    summary_path = data_dir / f"summary_boundary_time_{TAG}.csv"
    time_path = data_dir / f"boundary_time_{TAG}.csv"

    summary_rows = read_csv_rows(summary_path)
    time_rows = read_csv_rows(time_path)
    if not time_rows:
        raise ValueError("The time-series CSV is empty.")

    m = int(summary_rows[0]["m"])
    if m != M_DEFAULT:
        raise ValueError("Selected configuration and GP output have different conductors.")
    xleft = parse_gp_float(summary_rows[0]["X"])
    y0 = parse_gp_float(summary_rows[0]["y0"])
    t0 = parse_gp_float(summary_rows[0]["t0"])
    distinct_m = {int(row["M"]) for row in summary_rows}
    figure_dir = data_dir / "figures"
    figure_dir.mkdir(parents=True, exist_ok=True)
    if len(distinct_m) > 1:
        plot_multi_m_outputs(data_dir, figure_dir, summary_rows, time_rows,
                             m, y0, t0, args.side_samples)
        return

    summary = summary_rows[0]

    truncation = int(summary["M"])
    nseg_gp = int(summary["Nseg"])
    nseg = args.side_samples or nseg_gp
    if nseg < 32:
        raise ValueError("Use at least 32 samples per side.")

    # Parse the GP output, whose scientific notation can contain a space before E.
    t = np.asarray([parse_gp_float(row["t"]) for row in time_rows])
    winding = np.asarray([int(row["winding_integer"]) for row in time_rows])
    min_abs = np.asarray([parse_gp_float(row["min_abs_f"]) for row in time_rows])
    max_arg = np.asarray([parse_gp_float(row["max_arg_increment"]) for row in time_rows])
    eab = np.asarray([parse_gp_float(row["eAB_bound"]) for row in time_rows])
    ec = np.asarray([parse_gp_float(row["eC_bound"]) for row in time_rows])
    dt = np.asarray([parse_gp_float(row["dt"]) for row in time_rows])
    dt_bound = np.asarray([parse_gp_float(row["Dt_path_bound"]) for row in time_rows])

    # Recompute the two endpoint boundary images for plotting, on the same
    # counterclockwise rectangular mesh used by the GP calculation.
    xs, ys = boundary_points(xleft, y0, nseg)
    f0 = f_direct_points(xs, ys, 0.0, m, truncation)
    ft0 = f_direct_points(xs, ys, t0, m, truncation)
    plot_complex_boundary(figure_dir, "complex_boundary_t0", "0", f0, nseg)
    plot_complex_boundary(figure_dir, "complex_boundary_final", r"t_0", ft0, nseg)
    write_boundary_csv(figure_dir, "complex_boundary_data_t0", xs, ys, f0)
    write_boundary_csv(figure_dir, "complex_boundary_data_final", xs, ys, ft0)

    # Compare one point against the saved high-precision GP left-edge data.
    discrepancy_left = float("nan")
    if left_csv.exists():
        left_rows = read_csv_rows(left_csv)
        if left_rows:
            gp_left = complex(parse_gp_float(left_rows[0]["Re_f"]),
                              parse_gp_float(left_rows[0]["Im_f"]))
            discrepancy_left = abs(ft0[0] - gp_left)

    # Show the actual non-vanishing comparison directly. On each time slab,
    # the threshold includes the endpoint error bounds, the spatial mesh
    # allowance, ETA_NUM, and the temporal derivative allowance. The final
    # point is a separate endpoint check and has no temporal allowance.
    spatial_radius = parse_gp_float(summary["Dz_global"]) / (2.0 * nseg_gp)
    eta_num = parse_gp_float(summary.get("eta_num", "1e-8"))
    threshold = eab + ec + spatial_radius + eta_num + dt_bound * dt
    slab_ids = np.flatnonzero(dt > 0)
    fig, ax = plt.subplots(figsize=(7.2, 4.6), constrained_layout=True)
    ax.plot(t, min_abs, color="#1f5a94", lw=1.35,
            label=r"Sampled $\min_{\partial R_a}|f_t^L|$")
    if len(slab_ids):
        step_t = np.concatenate((t[slab_ids], [t[-1]]))
        step_threshold = np.concatenate((threshold[slab_ids],
                                         [threshold[slab_ids[-1]]]))
        ax.step(step_t, step_threshold, where="post", color="#d28e00", lw=1.15,
            label=(r"Threshold: $\eta_{num}+D_z/(2N_{seg})+"
                       r"\epsilon_{AB}(t_0)+\epsilon_C(t_j)+"
                       r"(D_t+\pi D_z/4)\Delta t_j$"))
    endpoint_threshold = eab[-1] + ec[-1] + spatial_radius + eta_num
    ax.scatter([t[-1]], [endpoint_threshold], marker="o", s=26,
               facecolors="white", edgecolors="#a33b32", zorder=4,
               label="Endpoint threshold (no time extrapolation)")
    ax.set_xlabel(r"$t$")
    ax.set_ylabel("Modulus / required threshold")
    ax.set_title(r"Boundary minimum versus the non-vanishing threshold")
    ax.grid(True, color="0.88", lw=0.55)
    ax.legend(loc="best", fontsize=8)
    save_figure(fig, figure_dir, "minimum_modulus_vs_threshold")

    # The local error envelopes have different scales, so show them separately
    # on a logarithmic axis instead of hiding the smaller contribution.
    fig, ax = plt.subplots(figsize=(7.2, 4.6), constrained_layout=True)
    ax.step(t, eab, where="post", color="#1f5a94", lw=1.2,
            label=r"$\epsilon_{AB}(t_0)$")
    ax.step(t, ec, where="post", color="#d28e00", lw=1.2,
            label=r"$\epsilon_C(t_j)$")
    ax.set_yscale("log")
    ax.set_xlabel(r"$t_j$")
    ax.set_ylabel("Error bound")
    ax.grid(True, which="both", color="0.88", lw=0.55)
    ax.legend(loc="best", fontsize=9)
    save_figure(fig, figure_dir, "error_bounds_over_time")

    # PARI/GP writes this table when the optional direct heat-integral scan
    # is enabled. These values are a numerical comparison, not a certificate.
    error_scan_path = data_dir / f"error_scan_{TAG}.csv"
    has_error_scan = error_scan_path.exists()
    residual = total_error = None
    if has_error_scan:
        residual, total_error = plot_error_scan(figure_dir, error_scan_path)

    # Winding is an integer-valued step plot; the second panel shows the
    # largest principal argument increment used in the polygonal computation.
    fig, axes = plt.subplots(2, 1, figsize=(7.2, 6.0), sharex=True,
                             constrained_layout=True)
    axes[0].step(t, winding, where="post", color="#1f5a94", lw=1.2)
    axes[0].scatter(t[::max(1, len(t)//20)],
                    winding[::max(1, len(t)//20)], s=13, color="#1f5a94")
    axes[0].set_ylabel("Winding number")
    axes[0].set_yticks([-1, 0, 1])
    axes[0].set_ylim(-1.2, 1.2)
    axes[0].grid(True, color="0.88", lw=0.55)
    axes[1].plot(t, max_arg, color="#a33b32", lw=1.1)
    axes[1].set_xlabel(r"$t_j$")
    axes[1].set_ylabel("Largest argument increment (rad)")
    axes[1].grid(True, color="0.88", lw=0.55)
    save_figure(fig, figure_dir, "winding_and_argument_increments")

    # Fourth panel: show only the temporal step sequence. Fifth panel: recover
    # the old time-evolving point count, using the current lemma's D_z bound.
    plot_temporal_step_size(figure_dir, t, dt)
    t_plot = np.linspace(0.0, t0, 41)
    derivative_data = [derivative_bounds_from_lemma(
        xleft, y0, float(tj), m, truncation) for tj in t_plot]
    dz_curve = np.asarray([pair[0] for pair in derivative_data])
    plot_mesh_point_evolution(figure_dir, t_plot, dz_curve)

    # Sixth panel: restore the old log-bound-vs-time presentation, but use the
    # explicit derivative bounds in the current manuscript lemma.
    derivative_ratios, _, _ = plot_derivative_bounds_over_time(
        figure_dir, xleft, y0, t0, m, truncation, time_rows)

    plot_spatial_mesh(figure_dir, xleft, y0, nseg_gp,
                      parse_gp_float(summary["Dz_global"]), spatial_radius)

    contact_stems = [
        "complex_boundary_t0",
        "complex_boundary_final",
        "minimum_modulus_vs_threshold",
        "error_bounds_over_time",
        "winding_and_argument_increments",
        "temporal_step_size",
        "mesh_point_evolution",
        "derivative_bounds_over_time",
    ]
    if has_error_scan:
        contact_stems[5:5] = ["error_residual_vs_total", "error_components"]
    make_contact_sheet(figure_dir, contact_stems)

    point_count = 4 * nseg_gp
    print("Figures saved in:", figure_dir)
    print("Boundary samples per side:", nseg)
    print("Time nodes:", len(time_rows),
          "; boundary evaluations:", len(time_rows) * point_count)
    print("Direct Python vs saved GP left-edge value at (X,y0,t0):",
          "not available" if math.isnan(discrepancy_left)
          else "%.6e" % discrepancy_left,
          "(visualization cross-check only)")
    print("Maximum sampled finite-difference / Lemma-bound ratios:",
          "Dz = %.6g; Dt = %.6g" % derivative_ratios,
          "(diagnostic samples; analytic curves use the current lemma)")
    if has_error_scan:
        ratio = float(np.max(residual / np.maximum(total_error, 1e-300)))
        print("Largest computed residual / (e_A+e_B+e_C0): %.6g" % ratio)
        if ratio > 1.0:
            print("WARNING: a sampled residual exceeds the displayed bound; inspect the formulas and the GP quadrature before using this comparison.")
        print("Residual plot uses a direct PARI/GP heat-integral quadrature; it is diagnostic, not a proof certificate.")
    else:
        print("No exact-error scan CSV found. Enable RUN_ERROR_SCAN in 03_region_a.gp to create the residual comparison plots.")
    print("Note: complex curves and finite differences are visualization diagnostics;")
    print("the winding/margin plots use the PARI/GP CSV and inherit its stated ETA_NUM condition.")


if __name__ == "__main__":
    main()
