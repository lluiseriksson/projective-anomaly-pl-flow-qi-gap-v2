#!/usr/bin/env python3
"""
Generate three publication-grade vector PDF figures for ARR-2026-1FKXRMCZSH9NHSY7 (v2).
Plotting values are derived directly from the exact mathematical models verified in
`src/verify_zero_float.py` and the Lean 4.36.0 formalization.
"""
from __future__ import annotations

from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT_DIR = Path(__file__).resolve().parent.parent / "figures"
OUT_DIR.mkdir(exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
})


def make_fig1_projective_anomaly_pf_tension() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 3.8), dpi=300)

    # Panel A: Z_2 parametric link H(g) = -g X - (1/g) Z (PF-tension vs exact toric limit)
    g_vals = np.geomspace(0.25, 4.0, 250)
    gap_vals = 2.0 * np.sqrt(g_vals**2 + 1.0 / g_vals**2)
    comm_X = np.sqrt(8.0) / g_vals
    comm_Z = np.sqrt(8.0) * g_vals

    ax1.loglog(g_vals, gap_vals, color="#1f4e79", lw=2.2, label=r"Spectral gap $\Delta(g) = 2\sqrt{g^2 + g^{-2}}$")
    ax1.loglog(g_vals, comm_X, color="#b83227", lw=1.8, ls="--", label=r"$\|[H(g), X]\|_F = 2\sqrt{2}/g$")
    ax1.loglog(g_vals, comm_Z, color="#2e7d32", lw=1.8, ls="-.", label=r"$\|[H(g), Z]\|_F = 2\sqrt{2}\,g$")

    # Highlight Pythagorean witness g = 3/4 (scaled by 4 => H = -3X - 4Z) and g = 1
    g_pts = np.array([0.25, 0.5, 1.0, 2.0, 4.0])
    ax1.scatter(g_pts, 2.0 * np.sqrt(g_pts**2 + 1.0 / g_pts**2), color="#1f4e79", s=26, zorder=5)
    ax1.annotate(r"Self-dual $g=1$: $\Delta = 2\sqrt{2}$, both $\|[H,\cdot]\|_F = 2\sqrt{2} > 0$",
                 xy=(1.0, 2.0 * np.sqrt(2.0)), xytext=(0.30, 12.0),
                 arrowprops=dict(arrowstyle="->", color="#333333", lw=0.9),
                 fontsize=8.0, bbox=dict(boxstyle="round,pad=0.25", fc="#f7f9fc", ec="#cccccc"))
    ax1.set_xlabel(r"Coupling parameter $g$")
    ax1.set_ylabel("Spectral gap / Frobenius commutator norm")
    ax1.set_title("(a) Finite-Volume PF Tension on $\\mathbb{Z}_2$ Link")
    ax1.legend(loc="lower center", frameon=True, framealpha=0.92)
    ax1.set_ylim(0.5, 25.0)

    # Panel B: Weyl-Heisenberg Z_d projective eigenvalue wheel (d = 2, 3, 4, 5)
    theta = np.linspace(0, 2 * np.pi, 300)
    ax2.plot(np.cos(theta), np.sin(theta), color="#cccccc", lw=1.0, ls=":")
    configs = [
        (2, "#1f4e79", "o", 0.58, r"$d=2$ ($\mathbb{Z}_2$ Pauli)"),
        (3, "#b83227", "s", 0.78, r"$d=3$ ($\mathbb{Q}[\omega_3]$)"),
        (4, "#2e7d32", "^", 0.96, r"$d=4$ ($\mathbb{Z}_4$)"),
        (5, "#7b3fa0", "D", 1.14, r"$d=5$ ($\mathbb{Z}_5$)"),
    ]
    for d, col, mk, rad, lbl in configs:
        ang = 2.0 * np.pi * np.arange(d) / d
        xs, ys = rad * np.cos(ang), rad * np.sin(ang)
        ax2.plot(np.append(xs, xs[0]), np.append(ys, ys[0]), color=col, lw=1.1, alpha=0.55)
        ax2.scatter(xs, ys, color=col, marker=mk, s=38, label=lbl, zorder=5)
    ax2.axhline(0, color="#aaaaaa", lw=0.6)
    ax2.axvline(0, color="#aaaaaa", lw=0.6)
    ax2.set_aspect("equal", "box")
    ax2.set_xlim(-1.35, 1.35)
    ax2.set_ylim(-1.35, 1.35)
    ax2.set_xlabel(r"$\mathrm{Re}(\omega_d^k)$ (scaled radius)")
    ax2.set_ylabel(r"$\mathrm{Im}(\omega_d^k)$ (scaled radius)")
    ax2.set_title(r"(b) Exact $d$-Fold Weyl-Heisenberg Multiplets")
    ax2.legend(loc="upper right", fontsize=7.6, frameon=True, framealpha=0.92)

    fig.tight_layout(pad=1.2)
    fig.savefig(OUT_DIR / "fig1_projective_anomaly_pf_tension.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2_gradient_flow_pl_and_flat_modes() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 3.8), dpi=300)

    # Panel A: Discrete gradient-flow energy decay (Hodge-fixed PL geometric vs quartic flat valley)
    Delta1 = np.array([[3, 0, 1, 0], [0, 3, 0, 1], [1, 0, 3, 0], [0, 1, 0, 3]], dtype=float)
    ks = np.arange(0, 13)
    x = np.array([1.0, 0.0, -1.0, 2.0])
    E0_h = 0.5 * x @ Delta1 @ x
    E_hodge = []
    for _ in ks:
        E_hodge.append(0.5 * (x @ Delta1 @ x) / E0_h)
        x = x - 0.25 * (Delta1 @ x)
    pl_bound = 0.5 ** ks

    # Quartic flat-valley E(t) = t^4, eta = 1/16, t_0 = 1/2
    t = 0.5
    E0_q = t**4
    E_quartic = []
    for _ in ks:
        E_quartic.append((t**4) / E0_q)
        t = t - (1.0 / 16.0) * (4.0 * t**3)

    ax1.semilogy(ks, pl_bound, color="#1f4e79", lw=1.9, ls="--", label=r"PL ceiling $(1 - \mu/L)^k = (1/2)^k$")
    ax1.semilogy(ks, E_hodge, color="#2e7d32", lw=2.1, marker="o", ms=4.5,
                 label=r"Filled $C_4$ Hodge $\Delta_1$ ($\eta=1/4$, exact)")
    ax1.semilogy(ks, E_quartic, color="#b83227", lw=2.1, marker="s", ms=4.5,
                 label=r"Quartic toron valley $E(t)=t^4$ ($\mu_{\mathrm{global}}=0$)")
    ax1.set_xlabel(r"Discrete gradient-flow iteration $k$")
    ax1.set_ylabel(r"Normalized excess energy $E(x_k)/E(x_0)$")
    ax1.set_title("(a) Geometric PL Contraction vs. Flat-Valley Stagnation")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)
    ax1.set_ylim(1e-5, 2.0)

    # Panel B: Exact eigenvalue spectra across the three C_4 / T^2 operators
    labels = [
        r"Unfixed $H_{\mathrm{YM}}$" + "\n" + r"($C_4$, $\lambda_{\min}=0$)",
        r"Unfilled $G=d_0 d_0^\top$" + "\n" + r"($S^1$, $b_1=1$)",
        r"Filled Hodge $\Delta_1$" + "\n" + r"($D^2$, $\lambda_{\min}=2$)",
        r"$2{\times}2$ Torus $\Delta_1$" + "\n" + r"($T^2$, $b_1=2$)",
    ]
    spectra = [
        [0, 0, 0, 4],
        [0, 2, 2, 4],
        [2, 2, 4, 4],
        [0, 0, 4, 4, 4, 4, 8, 8],
    ]
    xpos = np.arange(len(labels))
    for idx, spec in enumerate(spectra):
        vals, counts = np.unique(spec, return_counts=True)
        for v, c in zip(vals, counts):
            col = "#b83227" if v == 0 else "#1f4e79"
            ax2.scatter([idx], [v], s=35 + 22 * c, color=col, zorder=5, edgecolors="white", lw=0.7)
            ax2.text(idx + 0.13, v, f"×{c}", fontsize=8.0, va="center", color=col, fontweight="bold")
    ax2.axhline(0, color="#b83227", lw=1.0, ls=":", alpha=0.6)
    ax2.set_xticks(xpos)
    ax2.set_xticklabels(labels, fontsize=8.0)
    ax2.set_ylabel("Exact Hessian eigenvalue $\\lambda$")
    ax2.set_ylim(-0.8, 9.2)
    ax2.set_xlim(-0.45, 3.65)
    ax2.set_title("(b) Gauge & Harmonic Zero Modes vs. Hodge Gap")

    fig.tight_layout(pad=1.2)
    fig.savefig(OUT_DIR / "fig2_gradient_flow_pl_and_flat_modes.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig3_mi_vs_mass_gap_decoupling() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 3.8), dpi=300)

    # Panel A: (I(A:B), Delta) decoupling diagram
    eps_vals = np.array([0.0, 0.01, 0.1, 0.5, 1.0])
    ax1.plot(np.zeros_like(eps_vals), eps_vals, color="#b83227", lw=2.5, marker="o", ms=5.5,
             label=r"Family A: $H_A(\varepsilon)$, $I=0$, $\Delta=\varepsilon \to 0$")

    m_vals = np.arange(1, 7)
    I_bell = 2.0 * m_vals * np.log(2.0)
    for Delta, col, ls in [(0.5, "#1f4e79", "-"), (1.5, "#2e7d32", "--"), (2.5, "#7b3fa0", "-.")]:
        ax1.plot(I_bell, np.full_like(I_bell, Delta), color=col, lw=1.9, ls=ls, marker="s", ms=4.5,
                 label=rf"Family B: $m$ Bell pairs, $\Delta={Delta}$, $I=2m\ln 2$")

    ax1.scatter([0.0], [0.0], color="#000000", s=70, marker="*", zorder=6,
                label=r"Family C: Markov $I(A:C|B)=0$, $\Delta=0$")
    ax1.set_xlabel(r"Bipartite mutual information $I(A:B)$ (nats)")
    ax1.set_ylabel(r"Exact spectral mass gap $\Delta$")
    ax1.set_title(r"(a) Logical Decoupling of $I(A:B)$ and Mass Gap $\Delta$")
    ax1.set_xlim(-0.5, 9.0)
    ax1.set_ylim(-0.2, 3.1)
    ax1.legend(loc="upper right", fontsize=7.5, frameon=True, framealpha=0.92)

    # Panel B: Exact Pinsker-KL-Chi2 hierarchy along binary family p = (1/2 + t, 1/2 - t) vs q = (1/2, 1/2)
    ts = np.linspace(0.0, 0.45, 200)
    two_tv2 = 2.0 * ts**2
    kl = np.where(ts > 0, (0.5 + ts) * np.log(1.0 + 2.0 * ts) + (0.5 - ts) * np.log(1.0 - 2.0 * ts), 0.0)
    chi2 = 4.0 * ts**2

    ax2.plot(ts, chi2, color="#7b3fa0", lw=1.9, ls="-.", label=r"Pearson $\chi^2(p\|q) = 4t^2$")
    ax2.plot(ts, kl, color="#1f4e79", lw=2.2, label=r"Relative entropy $D_{\mathrm{KL}}(p\|q)$")
    ax2.plot(ts, two_tv2, color="#2e7d32", lw=1.9, ls="--", label=r"Pinsker lower bound $2\,\mathrm{TV}(p,q)^2 = 2t^2$")
    ax2.fill_between(ts, two_tv2, chi2, color="#d9e6f2", alpha=0.35)
    # Mark exact rational data-processing witness point (TV=1/6 -> 1/12)
    ax2.scatter([1.0 / 6.0], [1.0 / 6.0], color="#b83227", s=42, zorder=6,
                label=r"Exact DP witness: $\chi^2 = 1/6 \to 1/36$")
    ax2.scatter([1.0 / 12.0], [1.0 / 36.0], color="#b83227", s=42, marker="D", zorder=6)
    ax2.annotate("", xy=(1.0 / 12.0, 1.0 / 36.0), xytext=(1.0 / 6.0, 1.0 / 6.0),
                 arrowprops=dict(arrowstyle="->", color="#b83227", lw=1.3))
    ax2.set_xlabel(r"Bias parameter $t = \mathrm{TV}(p, q)$")
    ax2.set_ylabel("Information divergence (nats)")
    ax2.set_title(r"(b) Exact Hierarchy $2\,\mathrm{TV}^2 \leq D_{\mathrm{KL}} \leq \chi^2$ & DP")
    ax2.legend(loc="upper left", fontsize=7.6, frameon=True, framealpha=0.92)

    fig.tight_layout(pad=1.2)
    fig.savefig(OUT_DIR / "fig3_mi_vs_mass_gap_decoupling.pdf", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1_projective_anomaly_pf_tension()
    make_fig2_gradient_flow_pl_and_flat_modes()
    make_fig3_mi_vs_mass_gap_decoupling()
    print("Generated 3 vector PDF figures in", OUT_DIR)
