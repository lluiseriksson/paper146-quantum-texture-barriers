#!/usr/bin/env python3
"""
Adversarial verification suite for Paper 146 (60 independent tests).
Tests positive certificates, negative/boundary/tamper counterexamples,
exact Q and Q[i] matrix identities, AST purity, and determinism.
"""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verification"))

import verify_quantum_texture as vqt  # noqa: E402

F = Fraction
QI = vqt.QI
QI_ZERO = vqt.QI_ZERO
QI_ONE = vqt.QI_ONE
QI_I = vqt.QI_I


# ============================================================================
# Group A: AST Purity, Determinism, & All 16 Canonical Certificates (18 tests)
# ============================================================================


def test_01_ast_self_audit_zero_violations() -> None:
    violations = vqt.audit_source_zero_float(Path(vqt.__file__).resolve())
    assert violations == []


def test_02_ast_audit_catches_injected_float(tmp_path: Path) -> None:
    bad = tmp_path / "bad_float.py"
    bad.write_text("x = 0.25\n", encoding="utf-8")
    assert len(vqt.audit_source_zero_float(bad)) == 1


def test_03_ast_audit_catches_injected_math_import(tmp_path: Path) -> None:
    bad = tmp_path / "bad_import.py"
    bad.write_text("import math\nx = 1\n", encoding="utf-8")
    assert len(vqt.audit_source_zero_float(bad)) == 1


def test_04_ast_audit_catches_float_call(tmp_path: Path) -> None:
    bad = tmp_path / "bad_call.py"
    bad.write_text("x = float(1)\n", encoding="utf-8")
    assert len(vqt.audit_source_zero_float(bad)) == 1


def test_05_manifest_determinism() -> None:
    r1 = vqt.run_all_certificates()
    r2 = vqt.run_all_certificates()
    assert r1["manifest_sha256"] == r2["manifest_sha256"]
    assert len(r1["certificates"]) == 16


@pytest.mark.parametrize("idx", range(16))
def test_06_to_21_all_sixteen_certificates_pass(idx: int) -> None:
    payload = vqt.ALL_CERT_FUNCS[idx]()
    assert payload["id"] == f"C{idx + 1:02d}"
    digest = vqt.canonical_sha256(payload)
    assert len(digest) == 64


# ============================================================================
# Group B: Theorem 1 — Resolvent Criterion, Duality, Eq. (64) Refutation (12 tests)
# ============================================================================


def test_22_de_leon_eq64_exact_values() -> None:
    psi_r = lambda mu: F(3, 10) - F(1, 50) / (F(1, 10) + mu)
    psi_s = lambda mu: F(4, 10) - F(9, 50) / (F(6, 10) + mu)
    assert psi_s(F(3, 20)) - psi_r(F(3, 20)) == F(-3, 50)
    assert F(1) / (psi_r(F(1, 5)) + F(1, 5)) - F(1) / (psi_s(F(1, 5)) + F(1, 5)) == F(-14, 39)


def test_23_de_leon_eq64_sign_crossing_at_nine_tenths() -> None:
    psi_r = lambda mu: F(3, 10) - F(1, 50) / (F(1, 10) + mu)
    psi_s = lambda mu: F(4, 10) - F(9, 50) / (F(6, 10) + mu)
    # Strictly negative on (0, 9/10), zero at 9/10, strictly positive on (9/10, inf)
    assert psi_s(F(89, 100)) < psi_r(F(89, 100))
    assert psi_s(F(9, 10)) == psi_r(F(9, 10))
    assert psi_s(F(91, 100)) > psi_r(F(91, 100))


def test_24_de_leon_eq64_reverse_also_fails_grand_sum() -> None:
    # Reverse conversion sigma -> rho fails at mu -> infinity because p = 3/10 < 4/10 = q
    psi_r = lambda mu: F(3, 10) - F(1, 50) / (F(1, 10) + mu)
    psi_s = lambda mu: F(4, 10) - F(9, 50) / (F(6, 10) + mu)
    assert psi_r(F(10)) < psi_s(F(10))


def test_25_fenchel_moreau_ball_duality_exact() -> None:
    # For rho = [[p, x], [x, r]], F_rho(s) = min_{|w|^2 <= s} (p + 2 x w + r w^2)
    # At optimal w*(mu) = -x/(r+mu), s* = |w*(mu)|^2, we must have F_rho(s*) == psi_rho(mu) - mu*s*!
    p, x, r = F(3, 8), F(1, 5), F(3, 20)
    for mu in [F(1, 10), F(1, 4), F(1), F(3)]:
        w = -x / (r + mu)
        s_star = w * w
        val_primal = p + 2 * x * w + r * w * w
        psi_val = p - (x * x) / (r + mu)
        assert val_primal == psi_val - mu * s_star


def test_26_adversarial_non_contractive_filter_rejected() -> None:
    # Attempting to amplify e_1 by t11 = 2 violates I - T^T T >= 0
    T_bad = [[F(2), F(0)], [F(0), F(0)]]
    defect = vqt.mat_sub_q(vqt.eye_q(2), vqt.mat_mul_q(vqt.mat_trans_q(T_bad), T_bad))
    assert not vqt.is_psd_q(defect)


def test_27_adversarial_negative_remainder_rejected() -> None:
    # Using valid contraction T = I on eq. (64) analogue leaves indefinite remainder
    rho, sig, _ = vqt.superactivation_states(3)
    A = vqt.eye_q(3)
    rem = vqt.mat_sub_q(sig, vqt.mat_mul_q(vqt.mat_mul_q(A, rho), vqt.mat_trans_q(A)))
    assert not vqt.is_psd_q(rem)


def test_28_psi_interpolates_texture_weight_and_geometric_texture() -> None:
    rho, _, _ = vqt.superactivation_states(3)
    p = rho[0][0]
    c_rho = vqt.psi_q(rho, F(0))
    # Monotone increasing in mu from c_rho (mu -> 0) to p (mu -> inf)
    vals = [vqt.psi_q(rho, mu) for mu in [F(1, 1000), F(1, 10), F(1), F(1000)]]
    assert c_rho < vals[0] < vals[1] < vals[2] < vals[3] < p


def test_29_psi_is_strictly_concave_on_rationals() -> None:
    rho, _, _ = vqt.superactivation_states(3)
    mu1, mu2 = F(1, 10), F(9, 10)
    mid = (mu1 + mu2) / 2
    assert vqt.psi_q(rho, mid) > (vqt.psi_q(rho, mu1) + vqt.psi_q(rho, mu2)) / 2


def test_30_d2_incomparable_pair_detected_by_resolvent() -> None:
    # rho: p=1/2, x=2/5, r=1/2 => c_rho = 1/2 - 8/25 = 9/50
    # sig: q=2/5, y=0, s=3/5 => c_sig = 2/5 > 9/50, but q < p
    rho = [[F(1, 2), F(2, 5)], [F(2, 5), F(1, 2)]]
    sig = [[F(2, 5), F(0)], [F(0), F(3, 5)]]
    assert vqt.psi_q(sig, F(1, 100)) > vqt.psi_q(rho, F(1, 100))
    assert vqt.psi_q(sig, F(100)) < vqt.psi_q(rho, F(100))


def test_31_unitary_free_orbit_leaves_resolvent_invariant() -> None:
    # Orthogonal rotation V on maximally textured subspace of D=3 (Pythagorean 3-4-5)
    U = [
        [F(1), F(0), F(0)],
        [F(0), F(3, 5), F(-4, 5)],
        [F(0), F(4, 5), F(3, 5)],
    ]
    rho, _, _ = vqt.superactivation_states(3)
    rho_rot = vqt.mat_mul_q(vqt.mat_mul_q(U, rho), vqt.mat_trans_q(U))
    for mu in [F(1, 5), F(1), F(4)]:
        assert vqt.resolvent_q(rho, mu) == vqt.resolvent_q(rho_rot, mu)


def test_32_maximally_textured_source_dominates_all_targets() -> None:
    mt = [[F(0), F(0), F(0)], [F(0), F(2, 5), F(1, 5)], [F(0), F(1, 5), F(3, 5)]]
    _, sig, _ = vqt.superactivation_states(3)
    for mu in [F(1, 10), F(1), F(10)]:
        assert vqt.psi_q(mt, mu) == 0 <= vqt.psi_q(sig, mu)
        assert vqt.resolvent_q(mt, mu) == F(1) / mu >= vqt.resolvent_q(sig, mu)


def test_33_cor9_full_rank_source_cannot_reach_textured_pure_target() -> None:
    # Full-rank source has s = <f1|P_rho|f1> = 1 > q for any textured pure target (q < 1)
    rho, _, _ = vqt.superactivation_states(3)
    sig_pure = [[F(9, 10), F(3, 10), F(0)], [F(3, 10), F(1, 10), F(0)], [F(0), F(0), F(0)]]
    assert vqt.mat_rank_q(rho) == 3 and vqt.mat_rank_q(sig_pure) == 1
    # For small mu, R_sig(mu) ~ (1-q)/mu = 1/(10*mu) diverges while R_rho(mu) stays bounded!
    assert vqt.resolvent_q(sig_pure, F(1, 1000)) > vqt.resolvent_q(rho, F(1, 1000))


# ============================================================================
# Group C: Theorem 2 — Infinite Order Dimension & S_m Construction (9 tests)
# ============================================================================


def test_34_sm_invalid_dimension_d2_rejected() -> None:
    with pytest.raises(ValueError):
        vqt.build_sm_family(m=3, D=2)


def test_35_sm_s7_in_d3_all_entries_full_rank_and_exact() -> None:
    res = vqt.verify_sm_exact_global(m=7, D=3)
    assert res["offdiag_certified_all_mu"] == 42
    assert len(res["diag_failures"]) == 7


def test_36_sm_tamper_zero_eps_destroys_diagonal_separation() -> None:
    # If eps = 0, then psi_{sigma_i}(mu_i) == psi_{rho_i}(mu_i), so rho_i -> sigma_i would SUCCEED!
    rhos, sigs, mus, eps = vqt.build_sm_family(m=4, D=3)
    for i in range(4):
        # Adding eps back to q_i makes diagonal gap identically 0 at mu_i
        assert vqt.psi_q(sigs[i], mus[i]) + eps == vqt.psi_q(rhos[i], mus[i])


def test_37_sm_tamper_excessive_eps_breaks_off_diagonal() -> None:
    # If eps is made too large (say eps_bad = 1/100), off-diagonal conversions fail!
    rhos, sigs, mus, eps = vqt.build_sm_family(m=4, D=3)
    eps_bad = F(1, 100)
    # Gap at mu = mus[0] between sigma_1 and rho_0 after extra shift -(eps_bad - eps)
    val = vqt.psi_q(sigs[1], mus[0]) - vqt.psi_q(rhos[0], mus[0]) - (eps_bad - eps)
    assert val < 0


def test_38_sm_diagonal_failure_witnessed_uniquely_near_mu_i() -> None:
    # At mu = mu_j (j != i), psi_{sigma_i}(mu_j) > psi_{rho_i}(mu_j)!
    rhos, sigs, mus, _ = vqt.build_sm_family(m=5, D=3)
    for i in range(5):
        for j in range(5):
            diff = vqt.psi_q(sigs[i], mus[j]) - vqt.psi_q(rhos[i], mus[j])
            if i == j:
                assert diff < 0
            else:
                assert diff > 0


def test_39_sm_reverse_direction_all_fail_grand_sum() -> None:
    # Every sigma_j has q_j > p_0 - eps > p_i, so sigma_j -/-> rho_i for ALL i, j!
    rhos, sigs, _, _ = vqt.build_sm_family(m=5, D=3)
    for i in range(5):
        for j in range(5):
            assert sigs[j][0][0] > rhos[i][0][0]


def test_40_sm_all_sources_incomparable_pairwise() -> None:
    #Wait: check that rho_i and rho_j are incomparable for i != j!
    # At mu -> inf: p_i = p0 - a0*(r0-r)/(r0+mu_i)^2 is strictly INCREASING in mu_i.
    # At mu -> 0: psi_{rho_i}(0) = p0 - a0/r0 - a0*(r0-r)*mu_i^2/(r*r0*(r0+mu_i)^2) is strictly DECREASING in mu_i!
    rhos, _, _, _ = vqt.build_sm_family(m=5, D=3)
    for i in range(4):
        assert rhos[i][0][0] < rhos[i + 1][0][0]
        assert vqt.psi_q(rhos[i], F(0)) > vqt.psi_q(rhos[i + 1], F(0))


def test_41_sm_all_targets_incomparable_pairwise() -> None:
    # For sigma_j: q_j is strictly DECREASING in mu_j, while psi_{sigma_j}(0) is strictly INCREASING in mu_j!
    _, sigs, _, _ = vqt.build_sm_family(m=5, D=3)
    for j in range(4):
        assert sigs[j][0][0] > sigs[j + 1][0][0]
        assert vqt.psi_q(sigs[j], F(0)) < vqt.psi_q(sigs[j + 1], F(0))


def test_42_sm_uniform_algebraic_bound_large_mu() -> None:
    # Check Delta_{ij}(mu) >= (a0/2000)*min((mu_i-mu_j)^2, 8) at large mu = 100
    rhos, sigs, mus, eps = vqt.build_sm_family(m=5, D=3)
    a0 = F(1, 100)
    for i in range(5):
        for j in range(5):
            if i == j:
                continue
            delta = vqt.psi_q(sigs[j], F(100)) - vqt.psi_q(rhos[i], F(100)) + eps
            assert delta >= a0 * min((mus[i] - mus[j]) ** 2, F(8)) / F(2000)


# ============================================================================
# Group D: Theorem 3 — Super-Activation, Mellin Monotones, D=2 No-Activation (10 tests)
# ============================================================================


def test_43_superactivation_single_copy_failure_window() -> None:
    rho, sig, _ = vqt.superactivation_states(3)
    # Single-copy R_rho(mu) - R_sig(mu) is positive at mu=0 and mu->inf, negative at mu=1/4!
    assert vqt.resolvent_q(rho, F(1, 1000)) > vqt.resolvent_q(sig, F(1, 1000))
    assert vqt.resolvent_q(rho, F(1, 4)) - vqt.resolvent_q(sig, F(1, 4)) == F(-40, 22029)
    assert vqt.resolvent_q(rho, F(10)) > vqt.resolvent_q(sig, F(10))


def test_44_superactivation_exact_p_cat_coefficients_match_blueprint() -> None:
    c11 = vqt.cert_C11()
    P_cat = c11["P_cat_coeffs_d0_to_d6"]
    assert P_cat == [
        55045230669,
        925789662000,
        161688512880000,
        6619236940800000,
        37216712000000000,
        -233637248000000000,
        1267200000000000000,
    ]
    assert c11["sos_discriminant_4d6d4_minus_d5sq"] == 134057706132586496000000000000000000


def test_45_superactivation_exact_p2_coefficients_match_blueprint() -> None:
    c12 = vqt.cert_C12()
    P_2 = c12["P_2_coeffs_c0_to_c4"]
    assert P_2 == [
        874305522519,
        75058893958400,
        15904231279840000,
        -178111501696000000,
        810501120000000000,
    ]
    assert c12["sos_discriminant_4c4c2_minus_c3sq"] == 19837882023793202806784000000000000


def test_46_adversarial_trivial_catalyst_f1_cannot_activate() -> None:
    # Free state tau = f1 has eigenvalue 1 with weight 1 => R_{rho x f1}(mu) == R_rho(mu)
    rho, sig, _ = vqt.superactivation_states(3)
    f1_2 = [[F(1), F(0)], [F(0), F(0)]]
    assert (
        vqt.resolvent_q(vqt.mat_kron_q(rho, f1_2), F(1, 4))
        - vqt.resolvent_q(vqt.mat_kron_q(sig, f1_2), F(1, 4))
        == F(-40, 22029)
    )


def test_47_adversarial_maximally_mixed_catalyst_cannot_activate() -> None:
    # tau = I_2 / 2 has single eigenvalue 1/2 => R_{rho x tau}(mu) = 2 R_rho(2 mu),
    # which simply rescales mu -> 2*mu and still fails at mu = 1/8!
    rho, sig, _ = vqt.superactivation_states(3)
    mm2 = [[F(1, 2), F(0)], [F(0), F(1, 2)]]
    gap = vqt.resolvent_q(vqt.mat_kron_q(rho, mm2), F(1, 8)) - vqt.resolvent_q(
        vqt.mat_kron_q(sig, mm2), F(1, 8)
    )
    assert gap == 2 * F(-40, 22029) < 0


def test_48_adversarial_weakly_coherent_catalyst_fails_activation() -> None:
    # If coherence of tau is reduced from 2/5 to 1/50, catalytic conversion still fails at mu = 1/8!
    rho, sig, _ = vqt.superactivation_states(3)
    tau_weak = [[F(1, 2), F(1, 50)], [F(1, 50), F(1, 2)]]
    gap = vqt.resolvent_q(vqt.mat_kron_q(rho, tau_weak), F(1, 8)) - vqt.resolvent_q(
        vqt.mat_kron_q(sig, tau_weak), F(1, 8)
    )
    assert gap < 0


def test_49_d2_no_activation_incomparable_qubits_remain_inconvertible_under_catalyst() -> None:
    # Qubit pair where q < p (so rho -/-> sigma) remains inconvertible with ANY c_tau > 0 catalyst
    rho2 = [[F(1, 2), F(2, 5)], [F(2, 5), F(1, 2)]]
    sig2 = [[F(2, 5), F(0)], [F(0), F(3, 5)]]
    _, _, tau = vqt.superactivation_states(3)
    # Grand sum multiplicativity: (rho2 x tau)[0][0] > (sig2 x tau)[0][0]
    rt = vqt.mat_kron_q(rho2, tau)
    st = vqt.mat_kron_q(sig2, tau)
    assert rt[0][0] > st[0][0]
    assert vqt.resolvent_q(rt, F(100)) < vqt.resolvent_q(st, F(100))


def test_50_d2_no_activation_incomparable_qubits_fail_2copy() -> None:
    # Qubit pair where c_sig < c_rho (even with q > p) fails 2-copy because c_{rho^2} = c_rho^2 > c_sig^2
    rho2 = [[F(2, 5), F(0)], [F(0), F(3, 5)]]       # p=2/5, c_rho=2/5
    sig2 = [[F(1, 2), F(2, 5)], [F(2, 5), F(1, 2)]]  # q=1/2, c_sig=9/50 < 2/5
    r2 = vqt.mat_kron_q(rho2, rho2)
    s2 = vqt.mat_kron_q(sig2, sig2)
    assert vqt.psi_q(r2, F(0)) == F(4, 25)
    assert vqt.psi_q(s2, F(0)) == F(81, 2500)
    assert vqt.resolvent_q(r2, F(1, 1000)) < vqt.resolvent_q(s2, F(1, 1000))


def test_51_petz_renyi_alpha0_and_alpha2_exact_multiplicativity() -> None:
    rho, sig, tau = vqt.superactivation_states(3)
    rt = vqt.mat_kron_q(rho, tau)
    st = vqt.mat_kron_q(sig, tau)
    # alpha=0: p(rho x tau) = p(rho) * p(tau)
    assert rt[0][0] == rho[0][0] * tau[0][0]
    assert st[0][0] == sig[0][0] * tau[0][0]
    # alpha=2: R(0+) = 1/c satisfies R_{rho x tau}(0+) = R_rho(0+) * R_tau(0+)
    assert vqt.resolvent_q(rt, F(0)) == vqt.resolvent_q(rho, F(0)) * vqt.resolvent_q(tau, F(0))
    assert vqt.resolvent_q(st, F(0)) == vqt.resolvent_q(sig, F(0)) * vqt.resolvent_q(tau, F(0))


def test_52_superactivation_holds_in_d4_exact_8x8_catalyst() -> None:
    rho4, sig4, tau = vqt.superactivation_states(4)
    rt = vqt.mat_kron_q(rho4, tau)
    st = vqt.mat_kron_q(sig4, tau)
    # Resolvent at |f1> is independent of decoupled tail blocks (D >= 3)
    rho3, sig3, _ = vqt.superactivation_states(3)
    for mu in [F(1, 10), F(1, 4), F(1)]:
        assert vqt.resolvent_q(rt, mu) == vqt.resolvent_q(vqt.mat_kron_q(rho3, tau), mu)
        assert vqt.resolvent_q(st, mu) == vqt.resolvent_q(vqt.mat_kron_q(sig3, tau), mu)
        assert vqt.resolvent_q(rt, mu) > vqt.resolvent_q(st, mu)


# ============================================================================
# Group E: Theorem 4 — GKSL Normal Form, SOS Dissipation, Rank Barrier (8 tests)
# ============================================================================


def test_53_gksl_adversarial_nonzero_u_violates_fixed_point() -> None:
    H, Ls, _, _, _ = vqt._sample_gksl_system()
    # Tamper L1[1][0] = 1/5 (nonzero u_1)
    L1_bad = [list(row) for row in Ls[0]]
    L1_bad[1][0] = QI(F(1, 5), 0)
    f1_proj = [[QI_ONE if (i == 0 and j == 0) else QI_ZERO for j in range(3)] for i in range(3)]
    out = vqt.gksl_apply(H, [L1_bad, Ls[1]], f1_proj)
    assert out[1][1] == QI(F(1, 25), 0)


def test_54_gksl_adversarial_wrong_h_violates_fixed_point() -> None:
    H, Ls, _, _, _ = vqt._sample_gksl_system()
    # Tamper off-diagonal Hamiltonian coupling h[0]
    H_bad = [list(row) for row in H]
    H_bad[1][0] = H_bad[1][0] + QI(F(1, 7), 0)
    H_bad[0][1] = H_bad[1][0].conj()
    f1_proj = [[QI_ONE if (i == 0 and j == 0) else QI_ZERO for j in range(3)] for i in range(3)]
    out = vqt.gksl_apply(H_bad, Ls, f1_proj)
    assert out[1][0] == QI(0, F(-1, 7))


def test_55_gksl_preserves_trace_on_full_basis() -> None:
    H, Ls, _, _, _ = vqt._sample_gksl_system()
    for a in range(3):
        for b in range(3):
            E = [[QI_ONE if (r == a and c == b) else QI_ZERO for c in range(3)] for r in range(3)]
            LE = vqt.gksl_apply(H, Ls, E)
            tr = LE[0][0] + LE[1][1] + LE[2][2]
            assert tr == QI_ZERO


def test_56_gksl_pure_hamiltonian_gives_zero_resolvent_dissipation() -> None:
    # With no jump operators and H_hat |f1> = 0, -dR/dt == 0 identically
    _, _, H_hat, _, _ = vqt._sample_gksl_system()
    rho = [
        [QI(F(2, 5), 0), QI(F(1, 10), -F(1, 10)), QI(0, F(1, 20))],
        [QI(F(1, 10), F(1, 10)), QI(F(3, 10), 0), QI(F(1, 40), -F(1, 40))],
        [QI(0, -F(1, 20)), QI(F(1, 40), F(1, 40)), QI(F(3, 10), 0)],
    ]
    L_rho = vqt.gksl_apply(H_hat, [], rho)
    f1_vec = [QI_ONE, QI_ZERO, QI_ZERO]
    for mu in [F(1, 5), F(1), F(3)]:
        shifted = [[rho[i][j] + (QI(mu, 0) if i == j else QI_ZERO) for j in range(3)] for i in range(3)]
        w = vqt.mat_vec_qi(vqt.mat_inv_qi(shifted), f1_vec)
        assert vqt.inner_qi(w, vqt.mat_vec_qi(L_rho, w)) == QI_ZERO


def test_57_gksl_sos_dissipation_vanishes_at_fixed_point_f1() -> None:
    H, Ls, _, _, _ = vqt._sample_gksl_system()
    f1_proj = [[QI_ONE if (i == 0 and j == 0) else QI_ZERO for j in range(3)] for i in range(3)]
    L_f1 = vqt.gksl_apply(H, Ls, f1_proj)
    assert all(L_f1[i][j] == QI_ZERO for i in range(3) for j in range(3))


def test_58_gksl_g_trace_nonpositive() -> None:
    _, _, _, _, G = vqt._sample_gksl_system()
    tr_G = G[0][0] + G[1][1]
    # Re(Tr G) = -(1/2) sum_a ||C_a||_F^2 < 0
    assert tr_G.re < 0


def test_59_rank_non_decrease_positive_addition_cannot_drop_rank() -> None:
    # For any PSD X, Y, rank(X + Y) >= rank(X)
    X = [[F(1, 4), F(1, 4), F(0)], [F(1, 4), F(1, 4), F(0)], [F(0), F(0), F(1, 2)]]
    Y = [[F(1, 10), F(0), F(0)], [F(0), F(0), F(0)], [F(0), F(0), F(0)]]
    assert vqt.is_psd_q(X) and vqt.is_psd_q(Y)
    assert vqt.mat_rank_q(vqt.mat_add_q(X, Y)) >= vqt.mat_rank_q(X)


def test_60_singular_matrix_raises_in_exact_inversion() -> None:
    sing = [[F(1), F(1)], [F(1), F(1)]]
    with pytest.raises(ValueError):
        vqt.mat_inv_q(sing)
    sing_qi = [[QI_ONE, QI_I], [-QI_I, QI_ONE]]
    with pytest.raises(ValueError):
        vqt.mat_inv_qi(sing_qi)
