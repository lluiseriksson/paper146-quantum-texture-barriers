# Paper 146 — Quadratic-Ball Resolvent Duality, Infinite Order Dimension, Catalytic and Multi-Copy Super-Activation, and Lindbladian Rank Barriers in Quantum-State Texture

**Author:** Lluis Eriksson (Independent Researcher, ORCID: `0009-0006-7494-9040`)  
**Date:** November 28, 2026  
**Target Repository:** `https://github.com/lluiseriksson/paper146-quantum-texture-barriers` (`v1.0.1`)  
**Companion Record:** `ARR-2026-2T3GNZ9H5K8N2V4G` (*Resolvent Characterization of Free State Convertibility in Quantum-State Texture*)  
**Licenses:** MIT (code, Lean 4 formalization, tests, scripts) / CC-BY-4.0 (manuscript & figures)

---

## Overview

Building directly on J. A. de Leon (*State convertibility in quantum-state texture from a general form of free operations*, arXiv:2611.34865v1) and our companion scalar resolvent study (`ARR-2026-2T3GNZ9H5K8N2V4G`), this sequel establishes four complete structural, order-theoretic, multi-copy/catalytic, and Markovian dynamical theorems for the resource theory of quantum-state texture (QST) in arbitrary finite dimension $D \ge 2$:

1. **Theorem 1 — Complete State-Intrinsic Resolvent Convertibility Criterion ($D \ge 2$):**
   Eliminates the existential channel/filter SDP variable completely by proving mutual equivalence of deterministic QST convertibility $\rho \to \sigma$ with:
   - pointwise resolvent dominance $R_\sigma(\mu) \le R_\rho(\mu)$ for all $\mu > 0$, where $R_\rho(\mu) := \langle f_1|(\rho + \mu\mathbb{I}_D)^{-1}|f_1\rangle$,
   - Schur-complement dominance $\psi_\sigma(\mu) \ge \psi_\rho(\mu)$ for all $\mu > 0$ (interpolating texture weight $\mathcal{T}_w$ as $\mu \to 0^+$ and geometric texture $\mathcal{T}_g$ as $\mu \to \infty$), and
   - constrained quadratic-ball dominance $F_\sigma(r) \ge F_\rho(r)$ for all $r \ge 0$.
   Includes an exact closed-form refutation of de Leon Eq. (64) ($\psi_\sigma(3/20)-\psi_\rho(3/20) = -3/50 < 0$, $R_\rho(1/5)-R_\sigma(1/5) = -14/39 < 0$).

2. **Theorem 2 — Infinite Order Dimension & No-Go Theorem for Finite Complete Monotone Sets ($D \ge 3$):**
   Proves a sharp dimensional jump from $\dim_{\mathrm{ord}}(\mathcal{D}(\mathbb{C}^2), \to) = 2$ to $\dim_{\mathrm{ord}}(\mathcal{D}(\mathbb{C}^D), \to) = \infty$ for every $D \ge 3$ via an explicit full-rank rational-entry family realizing the standard example $S_m$ ($\rho_i \to \sigma_j \iff i \neq j$) for every $m \ge 1$, establishing that no finite set of (even discontinuous) monotones decides QST convertibility in $D \ge 3$.

3. **Theorem 3 — Multiplicative Tensor Convolution, Petz Rényi Mellin Monotones, & Sharp $D=2$ vs. $D \ge 3$ Super-Activation:**
   Derives the exact multiplicative dilation convolution $R_{\rho\otimes\tau}(\mu) = \sum_k \frac{w_k(\tau)}{t_k(\tau)} R_\rho(\mu/t_k(\tau))$, recovers the additive Petz Rényi monotones $D_\alpha(f_1\|\rho)$ ($\alpha \in [0, 2]$) via Mellin inversion, proves a sharp $D=2$ no-activation theorem (for all $c_\tau > 0$ and all $n \ge 1$), and constructs an explicit full-rank rational-entry $D \ge 3$ witness $(\rho, \sigma, \tau)$ that fails single-copy conversion ($R_\rho(1/4)-R_\sigma(1/4) = -40/22029 < 0$) while simultaneously exhibiting exact SOS-certified qubit-catalytic ($\rho\otimes\tau \to \sigma\otimes\tau$, degree-6 $P_{\mathrm{cat}}(\mu) > 0$) and 2-copy ($\rho^{\otimes 2} \to \sigma^{\otimes 2}$, degree-4 $P_2(\mu) > 0$) super-activation.

4. **Theorem 4 — GKSL Normal Form, Exact Sum-of-Squares Resolvent Dissipation, & Markovian Rank-Non-Decrease Barrier:**
   Characterizes all QST-free Lindblad generators $\mathcal{L}(f_1)=0$, establishes the canonical gauge ($\widetilde{L}_\alpha|f_1\rangle=0, \widehat{H}|f_1\rangle=0$), proves the exact filter semigroup $T_t = e^{tG}$ with $G+G^\dagger = -\sum_\alpha C_\alpha^\dagger C_\alpha \preceq 0$, derives the exact Sum-of-Squares resolvent dissipation identity
   $$-\frac{d}{dt}R_{\rho_t}(\mu) = \sum_\alpha \Bigl(\|\rho_t^{1/2}\widetilde{L}_\alpha^\dagger|w_t(\mu)\rangle\|_2^2 + \mu\|\widetilde{L}_\alpha|w_t(\mu)\rangle\|_2^2\Bigr) \ge 0,$$
   and proves the sharp Markovian rank-non-decrease barrier $\operatorname{rank}(\Lambda_t(\rho)) \ge \operatorname{rank}(\rho)$, ruling out complete reset, measure-and-prepare channels ($\det T = 0$), and every mixed-to-pure conversion of de Leon Corollary 9 from QST-free GKSL semigroups.

---

## Repository Structure

```text
.
├── paper/
│   ├── main.tex
│   ├── main.pdf
│   ├── references.bib
│   └── figures/
│       ├── fig1_resolvent_refutation_and_sm.png
│       ├── fig2_catalytic_and_2copy_superactivation.png
│       └── fig3_lindbladian_dissipation_and_rank_barrier.png
├── lean/
│   └── QuantumTextureBarriers.lean        # 20 constructive Lean 4.36.0 theorems (0 imports, 0 sorry, 0 Classical.choice)
├── verification/
│   └── verify_quantum_texture.py          # Zero-float AST-audited exact Q / Q[i] verifier (16 SHA-256 certs)
├── tests/
│   └── test_adversarial.py                # 60 adversarial pytest checks
├── scripts/
│   └── generate_figures.py                # Reproducible 300-DPI figure generator
├── airr_metadata_paper146.json
└── README.md
```

---

## Reproduction & Verification Commands

```bash
# 1. Lean 4.36.0 formal verification (0 external imports, 0 sorry, 0 Classical.choice, 0 warnings)
lean -DwarningAsError=true lean/QuantumTextureBarriers.lean

# 2. Pure-stdlib zero-float exact-Q / Q[i] verifier (AST self-audit + 16 canonical SHA-256 certificates)
python verification/verify_quantum_texture.py

# 3. Adversarial test suite (60/60 checks)
pytest -q tests/test_adversarial.py

# 4. Regenerate 300-DPI figures
python scripts/generate_figures.py

# 5. Compile manuscript
tectonic -X compile --keep-logs paper/main.tex
```

**Deterministic Manifest SHA-256:** `4d1e4c7477c8ee2503d318e9b7870d49716218b914d13a78f653ab6b08b7658b`
