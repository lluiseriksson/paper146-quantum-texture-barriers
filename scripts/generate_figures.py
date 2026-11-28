#!/usr/bin/env python3
"""
Generate 3 publication-quality 300-DPI PNG figures for Paper 146:
  1. paper/figures/fig1_resolvent_refutation_and_sm.png
     - Panel (a): Exact state-intrinsic resolvent refutation of de Leon Eq. (64)
       showing psi_sigma(mu) - psi_rho(mu) < 0 on (0, 9/10), crossing 0 at mu = 9/10,
       with exact witness points mu = 3/20 (-3/50) and mu = 1/5 (R_rho - R_sigma = -14/39).
     - Panel (b): Constructive S_5 standard-example family in D = 3:
       shifted curves psi_{sigma_j}(mu) - h_0(mu) (above) and psi_{rho_i}(mu) - h_0(mu) (below)
       touching h_0(mu) at distinct tangent points mu_1..mu_5, illustrating infinite order dimension.
  2. paper/figures/fig2_catalytic_and_2copy_superactivation.png
     - Panel (a): Single-copy failure R_rho(mu) - R_sigma(mu) dipping strictly below 0
       at mu = 1/4 (-40/22029), despite q > p and c_sigma > c_rho.
     - Panel (b): Simultaneous qubit-catalytic (rho x tau -> sigma x tau) and
       2-copy (rho^{x2} -> sigma^{x2}) super-activation: both resolvent gaps stay
       strictly positive for all mu > 0 (certified by exact degree-6 & degree-4 SOS polynomials).
  3. paper/figures/fig3_lindbladian_dissipation_and_rank_barrier.png
     - Panel (a): Exact GKSL Sum-of-Squares resolvent dissipation -dR_{rho_t}(mu)/dt >= 0
       and spectral-measure relaxation of rho_t = exp(t L)(rho_0) across mu > 0.
     - Panel (b): Sharp Markovian Rank-Non-Decrease Barrier: evolution of smallest eigenvalue
       lambda_min(rho_t) > 0 for finite t (rank preserved = 3) vs. non-Markovian rank-dropping
       channels (complete reset rank 3 -> 1, Cor. 9 mixed-to-pure rank 2 -> 1, measure-and-prepare det T = 0).

Author: Lluis Eriksson (ORCID: 0009-0006-7494-9040)
Date:   November 28, 2026
License: MIT
"""

from __future__ import annotations

from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FormatStrFormatter

OUT_DIR = Path(__file__).resolve().parents[1] / "paper" / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)

# Clean publication rcParams
plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "axes.linewidth": 0.9,
    "lines.linewidth": 2.0,
    "figure.dpi": 300,
    "savefig.dpi": 300,
})


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), constrained_layout=True)

    # --- Panel (a): de Leon Eq. (64) resolvent / Schur-function refutation ---
    mu = np.linspace(0.001, 2.2, 1000)
    psi_rho = 0.3 - 0.02 / (0.1 + mu)
    psi_sig = 0.4 - 0.18 / (0.6 + mu)
    diff = psi_sig - psi_rho

    ax1.axhline(0.0, color="#444444", lw=1.0, ls="--", zorder=1)
    ax1.fill_between(mu, diff, 0.0, where=(diff < 0), color="#d62728", alpha=0.16,
                     label=r"Inconvertibility window $\mu \in (0, 9/10)$")
    ax1.fill_between(mu, diff, 0.0, where=(diff >= 0), color="#1f77b4", alpha=0.12,
                     label=r"Positive branch $\mu > 9/10$")
    ax1.plot(mu, diff, color="#1f4e79", lw=2.2,
             label=r"$\psi_\sigma(\mu) - \psi_\rho(\mu) = \frac{\mu(10\mu - 9)}{2(1+10\mu)(3+5\mu)}$")

    # Mark mu = 3/20 and mu = 9/10
    mu_w = 3.0 / 20.0
    diff_w = -3.0 / 50.0
    ax1.scatter([mu_w], [diff_w], color="#c0392b", s=55, zorder=5, edgecolor="white", linewidth=0.8)
    ax1.annotate(
        r"Exact witness $(\mu = \frac{3}{20},\; \Delta\psi = -\frac{3}{50})$",
        xy=(mu_w, diff_w),
        xytext=(0.55, -0.056),
        fontsize=8.5,
        color="#8b0000",
        arrowprops=dict(arrowstyle="->", color="#8b0000", lw=1.1, connectionstyle="arc3,rad=0.12"),
        bbox=dict(boxstyle="round,pad=0.25", fc="#fff5f5", ec="#c0392b", lw=0.7),
    )

    ax1.scatter([0.9], [0.0], color="#2c3e50", s=45, zorder=5, edgecolor="white", linewidth=0.8)
    ax1.annotate(
        r"Zero crossing $\mu = \frac{9}{10}$",
        xy=(0.9, 0.0),
        xytext=(1.18, -0.022),
        fontsize=8.5,
        color="#2c3e50",
        arrowprops=dict(arrowstyle="->", color="#2c3e50", lw=1.0),
    )

    ax1.set_xlim(0.0, 2.2)
    ax1.set_ylim(-0.072, 0.048)
    ax1.set_xlabel(r"Spectral regularization parameter $\mu$")
    ax1.set_ylabel(r"Schur-complement gap $\psi_\sigma(\mu) - \psi_\rho(\mu)$")
    ax1.set_title(r"(a) Exact Refutation of de Leon Eq. (64) ($D=3$)")
    ax1.grid(True, alpha=0.25, ls=":")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

    # --- Panel (b): S_5 tangent-curve construction in D=3 ---
    r, r0, s, a0 = 0.1, 0.2, 0.3, 0.01
    mu2 = np.linspace(0.02, 1.35, 900)
    m = 5
    mus_k = [i / m for i in range(1, m + 1)]
    colors = ["#1b9e77", "#d95f02", "#7570b3", "#e7298a", "#2b5c8f"]

    ax2.axhline(0.0, color="#222222", lw=1.3, ls="-", label=r"Base curve $h_0(\mu)$ (reference $0$)")
    for idx, mk_pt in enumerate(mus_k):
        # Upper curve: psi_{sigma_j}(mu) - h_0(mu) (before -eps shift)
        up = a0 * (s - r0) * (mu2 - mk_pt) ** 2 / ((r0 + mk_pt) ** 2 * (r0 + mu2) * (s + mu2))
        # Lower curve: psi_{rho_i}(mu) - h_0(mu)
        lo = -a0 * (r0 - r) * (mu2 - mk_pt) ** 2 / ((r0 + mk_pt) ** 2 * (r0 + mu2) * (r + mu2))
        # Scale by 1e4 for crisp y-axis ticks
        lbl = rf"$\mu_{idx+1} = {idx+1}/5$"
        ax2.plot(mu2, up * 1e4, color=colors[idx], lw=1.7, ls="-", label=lbl)
        ax2.plot(mu2, lo * 1e4, color=colors[idx], lw=1.7, ls="--")
        ax2.scatter([mk_pt], [0.0], color=colors[idx], s=36, zorder=6, edgecolor="white", linewidth=0.6)

    ax2.text(0.05, 4.45, r"Targets $\psi_{\sigma_j}-h_0$ (solid)", fontsize=8.0,
             color="#1a1a1a", bbox=dict(boxstyle="round,pad=0.20", fc="#f4f8fb", ec="#88aacc", lw=0.7))
    ax2.text(0.05, -6.05, r"Sources $\psi_{\rho_i}-h_0$ (dashed)", fontsize=8.0,
             color="#1a1a1a", bbox=dict(boxstyle="round,pad=0.20", fc="#fdf6f0", ec="#cc9977", lw=0.7))

    ax2.set_xlim(0.02, 1.35)
    ax2.set_ylim(-6.8, 5.6)
    ax2.set_xlabel(r"Spectral regularization parameter $\mu$")
    ax2.set_ylabel(r"Deviation from $h_0(\mu)$ ($\times 10^{-4}$)")
    ax2.set_title(r"(b) Tangent Realization of $S_5$ ($\dim_{\mathrm{ord}} = \infty$, $D \geq 3$)")
    ax2.grid(True, alpha=0.25, ls=":")
    ax2.legend(loc="lower right", ncol=2, frameon=True, framealpha=0.94, fontsize=7.4, columnspacing=0.9, handlelength=1.5)

    fig.savefig(OUT_DIR / "fig1_resolvent_refutation_and_sm.png", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), constrained_layout=True)

    # Exact rational functions for super-activation witness
    def R_rho(mu):
        return (0.15 + mu) / (mu ** 2 + 0.525 * mu + 13.0 / 800.0)

    def R_sig(mu):
        return (0.35 + mu) / (mu ** 2 + 0.7745 * mu + 2343.0 / 40000.0)

    # --- Panel (a): Single-copy violation ---
    mu1 = np.linspace(0.01, 1.2, 1200)
    gap1 = R_rho(mu1) - R_sig(mu1)

    ax1.axhline(0.0, color="#444444", lw=1.0, ls="--", zorder=1)
    ax1.fill_between(mu1, gap1 * 1e3, 0.0, where=(gap1 < 0), color="#d62728", alpha=0.22,
                     label=r"Single-copy failure ($\Delta R_1 < 0$)")
    ax1.plot(mu1, gap1 * 1e3, color="#b03a2e", lw=2.2,
             label=r"$R_\rho(\mu) - R_\sigma(\mu)$ ($\times 10^{-3}$)")

    mu_star = 0.25
    gap_star = (-40.0 / 22029.0) * 1e3
    ax1.scatter([mu_star], [gap_star], color="#900c3f", s=55, zorder=5, edgecolor="white", lw=0.8)
    ax1.annotate(
        r"Exact violation at $\mu = \frac{1}{4}$:" + "\n" + r"$-\frac{40}{22029} \approx -1.816 \times 10^{-3}$",
        xy=(mu_star, gap_star),
        xytext=(0.48, -1.85),
        fontsize=8.3,
        color="#7b002c",
        arrowprops=dict(arrowstyle="->", color="#7b002c", lw=1.1, connectionstyle="arc3,rad=-0.1"),
        bbox=dict(boxstyle="round,pad=0.25", fc="#fff5f7", ec="#900c3f", lw=0.7),
    )

    ax1.set_xlim(0.01, 1.2)
    ax1.set_ylim(-2.6, 5.2)
    ax1.set_xlabel(r"Spectral regularization parameter $\mu$")
    ax1.set_ylabel(r"Single-copy gap $R_\rho(\mu) - R_\sigma(\mu)$ ($\times 10^{-3}$)")
    ax1.set_title(r"(a) Single-Copy Obstruction: $\rho \nrightarrow \sigma$ ($D \geq 3$)")
    ax1.grid(True, alpha=0.25, ls=":")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

    # --- Panel (b): Catalytic & 2-copy super-activation (strictly positive on all mu > 0) ---
    mu2 = np.geomspace(1e-3, 3.0, 1200)

    # Catalytic: R_{X x tau}(mu) = (1/2)/(9/10) R_X(10 mu / 9) + (1/2)/(1/10) R_X(10 mu)
    gap_cat = (
        (0.5 / 0.9) * (R_rho(mu2 / 0.9) - R_sig(mu2 / 0.9))
        + (0.5 / 0.1) * (R_rho(mu2 / 0.1) - R_sig(mu2 / 0.1))
    )

    # 2-copy exact formula from Theorem 3
    def R_sq(p, x2, r, mu):
        s1 = p + r
        s2 = p * r - x2
        disc = s1 ** 2 - 4 * s2
        two_w = 2 * x2 / disc
        return two_w / (s2 + mu) + ((1 - two_w) * mu + r ** 2 - two_w * s2) / (mu ** 2 + (s1 ** 2 - 2 * s2) * mu + s2 ** 2)

    gap_2c = R_sq(3 / 8, 1 / 25, 3 / 20, mu2) - R_sq(849 / 2000, 9 / 100, 7 / 20, mu2)

    ax2.loglog(mu2, gap_cat, color="#1f77b4", lw=2.3,
               label=r"Qubit catalyst: $R_{\rho\otimes\tau}(\mu) - R_{\sigma\otimes\tau}(\mu) > 0$")
    ax2.loglog(mu2, gap_2c, color="#2ca02c", lw=2.3, ls="-.",
               label=r"2-copy: $R_{\rho^{\otimes 2}}(\mu) - R_{\sigma^{\otimes 2}}(\mu) > 0$")

    ax2.annotate(
        r"SOS-certified positive" + "\n" + r"for ALL $\mu > 0$ ($P_{\mathrm{cat}}, P_2 > 0$)",
        xy=(0.06, 0.08),
        xytext=(0.0022, 0.0045),
        fontsize=8.4,
        color="#145a32",
        bbox=dict(boxstyle="round,pad=0.28", fc="#f2fbf4", ec="#2ca02c", lw=0.8),
    )

    ax2.set_xlim(1e-3, 3.0)
    ax2.set_ylim(1e-3, 1.5e3)
    ax2.set_xlabel(r"Spectral regularization parameter $\mu$ (log scale)")
    ax2.set_ylabel(r"Resolvent dominance gap (log scale)")
    ax2.set_title(r"(b) Catalytic & 2-Copy Super-Activation ($\forall \mu > 0$)")
    ax2.grid(True, which="both", alpha=0.22, ls=":")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.93)

    fig.savefig(OUT_DIR / "fig2_catalytic_and_2copy_superactivation.png", bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), constrained_layout=True)

    # Explicit D=3 QST-free GKSL generator in canonical gauge:
    # H_hat = diag(0, H_perp), L_tilde = [[0, v^dag], [0, M_tilde]]
    H_hat = np.array([
        [0.0, 0.0, 0.0],
        [0.0, 0.6, 0.2 - 0.4j],
        [0.0, 0.2 + 0.4j, -0.2],
    ], dtype=complex)
    Lt1 = np.array([
        [0.0, 0.5, -0.5j],
        [0.0, -0.5 - 1.0j, 0.25j],
        [0.0, -0.25, -1.0 - 0.5j],
    ], dtype=complex)
    Lt2 = np.array([
        [0.0, -1j / 3.0, 1.0 / 3.0],
        [0.0, -5.0 / 3.0 + 4j / 3.0, 1.0 / 6.0],
        [0.0, -1j / 6.0, -1.5 + 1.0j],
    ], dtype=complex)
    Lts = [Lt1, Lt2]

    def lindblad(rho):
        out = -1j * (H_hat @ rho - rho @ H_hat)
        for L in Lts:
            Ld = L.conj().T
            LdL = Ld @ L
            out += L @ rho @ Ld - 0.5 * (LdL @ rho + rho @ LdL)
        return out

    # Initial full-rank coherent state rho_0
    rho0 = np.array([
        [0.40, 0.10 - 0.10j, 0.05j],
        [0.10 + 0.10j, 0.30, 0.025 - 0.025j],
        [-0.05j, 0.025 + 0.025j, 0.30],
    ], dtype=complex)

    # RK4 time integration from t=0 to t=2.0
    dt = 0.004
    steps = 500
    ts = np.linspace(0.0, dt * steps, steps + 1)
    rhos = [rho0.copy()]
    cur = rho0.copy()
    for _ in range(steps):
        k1 = lindblad(cur)
        k2 = lindblad(cur + 0.5 * dt * k1)
        k3 = lindblad(cur + 0.5 * dt * k2)
        k4 = lindblad(cur + dt * k3)
        cur = cur + (dt / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)
        cur = 0.5 * (cur + cur.conj().T)
        rhos.append(cur.copy())

    f1 = np.array([1.0, 0.0, 0.0], dtype=complex)
    I3 = np.eye(3, dtype=complex)

    # --- Panel (a): Exact SOS resolvent dissipation rate -dR/dt >= 0 ---
    mu_vals = [0.1, 0.25, 0.5, 1.0]
    cols = ["#1f77b4", "#d95f02", "#2ca02c", "#7570b3"]
    for mu_v, col in zip(mu_vals, cols):
        rates = []
        for rmat in rhos:
            w = np.linalg.solve(rmat + mu_v * I3, f1)
            # Compute exact SOS formula: sum_a (<Lt^dag w | rho | Lt^dag w> + mu ||Lt w||^2)
            sos = 0.0
            for L in Lts:
                u = L.conj().T @ w
                z = L @ w
                sos += float(np.real(np.vdot(u, rmat @ u))) + mu_v * float(np.real(np.vdot(z, z)))
            rates.append(sos)
        ax1.semilogy(ts, rates, color=col, lw=2.0, label=rf"$\mu = {mu_v}$")

    ax1.set_xlim(0.0, 2.0)
    ax1.set_ylim(1.5e-2, 1.2e1)
    ax1.set_xlabel(r"Evolution time $t$")
    ax1.set_ylabel(r"Resolvent dissipation $-\frac{d}{dt}R_{\rho_t}(\mu)$ (log scale)")
    ax1.set_title(r"(a) Exact SOS Resolvent Dissipation ($-\dot{R}_{\rho_t} \geq 0$)")
    ax1.grid(True, which="both", alpha=0.22, ls=":")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

    # --- Panel (b): Markovian Rank-Non-Decrease Barrier ---
    lam_min = []
    det_abs = []
    # Filter generator G = -i H_perp - 1/2 sum C_a^dag C_a
    C1, C2 = Lt1[:, 1:], Lt2[:, 1:]
    G = -1j * H_hat[1:, 1:] - 0.5 * (C1.conj().T @ C1 + C2.conj().T @ C2)
    tr_G_re = float(np.real(np.trace(G)))

    for rmat, t_val in zip(rhos, ts):
        eigs = np.linalg.eigvalsh(rmat)
        lam_min.append(max(float(eigs[0]), 1e-12))
        det_abs.append(np.exp(t_val * tr_G_re))

    ax2.semilogy(ts, lam_min, color="#1f4e79", lw=2.3,
                 label=r"$\lambda_{\min}(\rho_t) > 0$ (rank $= 3$ for all $t < \infty$)")
    ax2.semilogy(ts, det_abs, color="#d95f02", lw=2.0, ls="--",
                 label=r"$|\det T_t| = e^{t\,\mathrm{Re}\,\mathrm{Tr}\,G} > 0$")

    # Mark forbidden rank-drop floor
    ax2.axhline(1e-5, color="#c0392b", lw=1.2, ls=":")
    ax2.fill_between(ts, 1e-6, 1e-5, color="#c0392b", alpha=0.14)
    ax2.text(
        1.0, 2.7e-6,
        r"Rank-drop barrier ($\lambda_{\min}=0$): Reset, M&P ($\det T = 0$), Cor. 9 non-Markovian",
        fontsize=7.6, color="#8b0000", ha="center", va="center",
    )

    ax2.set_xlim(0.0, 2.0)
    ax2.set_ylim(1e-6, 1.5)
    ax2.set_xlabel(r"Evolution time $t$")
    ax2.set_ylabel(r"Minimum eigenvalue / $|\det T_t|$ (log scale)")
    ax2.set_title(r"(b) Sharp Markovian Rank-Non-Decrease Barrier")
    ax2.grid(True, which="both", alpha=0.22, ls=":")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

    fig.savefig(OUT_DIR / "fig3_lindbladian_dissipation_and_rank_barrier.png", bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    make_fig1()
    make_fig2()
    make_fig3()
    for name in (
        "fig1_resolvent_refutation_and_sm.png",
        "fig2_catalytic_and_2copy_superactivation.png",
        "fig3_lindbladian_dissipation_and_rank_barrier.png",
    ):
        p = OUT_DIR / name
        assert p.exists() and p.stat().st_size > 10_000, f"Figure missing or empty: {p}"
        print(f"GENERATED: {p.name} ({p.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
