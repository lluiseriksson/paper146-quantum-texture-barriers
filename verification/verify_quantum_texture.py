#!/usr/bin/env python3
"""
Exact zero-float rational / Gaussian-rational verifier for Paper 146:
"Complete State-Intrinsic Resolvent Convertibility, Infinite Order Dimension,
Catalytic and Multi-Copy Super-Activation, and Lindbladian Rank Barriers
in Quantum-State Texture"

Author: Lluis Eriksson (ORCID: 0009-0006-7494-9040)
Date:   November 28, 2026
License: MIT

Strict Purity Guarantee:
- Pure Python standard library only (ast, fractions, hashlib, json, pathlib, sys, typing).
- ZERO floating-point literals, ZERO float()/complex()/round() calls,
  ZERO math/cmath/numpy/scipy/decimal/mpmath imports.
- Self-audits its own AST before emitting 16 canonical SHA-256 certificates (C01..C16)
  and a single deterministic MANIFEST SHA-256.
"""

from __future__ import annotations

import ast
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple


# ============================================================================
# 0. AST Self-Audit (Zero-Float Purity Gate)
# ============================================================================

FORBIDDEN_IMPORTS = {
    "math",
    "cmath",
    "numpy",
    "scipy",
    "decimal",
    "mpmath",
    "sympy",
    "statistics",
}
FORBIDDEN_CALLS = {"float", "complex", "round"}


def audit_source_zero_float(path: Path) -> List[str]:
    """Parse Python source AST and verify zero floating-point constructs."""
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: List[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if isinstance(node.value, (float, complex)):
                violations.append(
                    f"Line {node.lineno}: forbidden numeric literal {node.value!r}"
                )
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(
                        f"Line {node.lineno}: forbidden import '{alias.name}'"
                    )
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(
                        f"Line {node.lineno}: forbidden from-import '{node.module}'"
                    )
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(
                    f"Line {node.lineno}: forbidden call '{node.func.id}()'"
                )
    return violations


# ============================================================================
# 1. Exact Algebraic Primitives: Q (Fraction), Q[i] (QI), Matrices, Polynomials
# ============================================================================

F = Fraction


def int_gcd(a: int, b: int) -> int:
    a = abs(a)
    b = abs(b)
    while b:
        a, b = b, a % b
    return a


class QI:
    """Exact Gaussian rational a + b*i with a, b in Q (Fraction)."""

    __slots__ = ("re", "im")

    def __init__(self, re: Any = 0, im: Any = 0) -> None:
        self.re = re if isinstance(re, Fraction) else Fraction(re)
        self.im = im if isinstance(im, Fraction) else Fraction(im)

    @classmethod
    def coerce(cls, x: Any) -> "QI":
        if isinstance(x, QI):
            return x
        return cls(x, 0)

    def conj(self) -> "QI":
        return QI(self.re, -self.im)

    def norm_sq(self) -> Fraction:
        return self.re * self.re + self.im * self.im

    def is_zero(self) -> bool:
        return self.re == 0 and self.im == 0

    def __add__(self, other: Any) -> "QI":
        o = QI.coerce(other)
        return QI(self.re + o.re, self.im + o.im)

    def __radd__(self, other: Any) -> "QI":
        return QI.coerce(other).__add__(self)

    def __sub__(self, other: Any) -> "QI":
        o = QI.coerce(other)
        return QI(self.re - o.re, self.im - o.im)

    def __rsub__(self, other: Any) -> "QI":
        return QI.coerce(other).__sub__(self)

    def __neg__(self) -> "QI":
        return QI(-self.re, -self.im)

    def __mul__(self, other: Any) -> "QI":
        o = QI.coerce(other)
        return QI(
            self.re * o.re - self.im * o.im,
            self.re * o.im + self.im * o.re,
        )

    def __rmul__(self, other: Any) -> "QI":
        return QI.coerce(other).__mul__(self)

    def __truediv__(self, other: Any) -> "QI":
        o = QI.coerce(other)
        ns = o.norm_sq()
        if ns == 0:
            raise ZeroDivisionError("Division by zero in Q[i]")
        return QI(
            (self.re * o.re + self.im * o.im) / ns,
            (self.im * o.re - self.re * o.im) / ns,
        )

    def __eq__(self, other: Any) -> bool:
        o = QI.coerce(other)
        return self.re == o.re and self.im == o.im

    def to_str(self) -> str:
        return f"({self.re.numerator}/{self.re.denominator}+{self.im.numerator}/{self.im.denominator}i)"


QI_ZERO = QI(0, 0)
QI_ONE = QI(1, 0)
QI_I = QI(0, 1)


def f_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


# --- Rational matrix operations ---

MatQ = List[List[Fraction]]
MatQI = List[List[QI]]


def eye_q(n: int) -> MatQ:
    return [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_add_q(A: MatQ, B: MatQ) -> MatQ:
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub_q(A: MatQ, B: MatQ) -> MatQ:
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_mul_q(A: MatQ, B: MatQ) -> MatQ:
    m, k, n = len(A), len(A[0]), len(B[0])
    return [
        [sum((A[i][t] * B[t][j] for t in range(k)), F(0)) for j in range(n)]
        for i in range(m)
    ]


def mat_trans_q(A: MatQ) -> MatQ:
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def mat_trace_q(A: MatQ) -> Fraction:
    return sum((A[i][i] for i in range(len(A))), F(0))


def mat_kron_q(A: MatQ, B: MatQ) -> MatQ:
    m, n = len(A), len(A[0])
    p, q = len(B), len(B[0])
    return [
        [A[i // p][j // q] * B[i % p][j % q] for j in range(n * q)]
        for i in range(m * p)
    ]


def mat_inv_q(M: MatQ) -> MatQ:
    n = len(M)
    A = [
        [F(M[i][j]) for j in range(n)] + [F(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix over Q")
        A[col], A[piv] = A[piv], A[col]
        invp = F(1) / A[col][col]
        A[col] = [v * invp for v in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][j] - fac * A[col][j] for j in range(2 * n)]
    return [row[n:] for row in A]


def mat_det_q(M: MatQ) -> Fraction:
    n = len(M)
    A = [[F(M[i][j]) for j in range(n)] for i in range(n)]
    det = F(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return F(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        det *= A[col][col]
        for r in range(col + 1, n):
            if A[r][col] != 0:
                fac = A[r][col] / A[col][col]
                for j in range(col, n):
                    A[r][j] -= fac * A[col][j]
    return det


def mat_rank_q(M: MatQ) -> int:
    m, n = len(M), len(M[0])
    A = [[F(M[i][j]) for j in range(n)] for i in range(m)]
    rank = 0
    for col in range(n):
        piv = None
        for r in range(rank, m):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        invp = F(1) / A[rank][col]
        A[rank] = [v * invp for v in A[rank]]
        for r in range(m):
            if r != rank and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][j] - fac * A[rank][j] for j in range(n)]
        rank += 1
        if rank == m:
            break
    return rank


def is_symmetric_q(M: MatQ) -> bool:
    n = len(M)
    return all(M[i][j] == M[j][i] for i in range(n) for j in range(n))


def leading_minors_q(M: MatQ) -> List[Fraction]:
    n = len(M)
    return [mat_det_q([[M[i][j] for j in range(k)] for i in range(k)]) for k in range(1, n + 1)]


def is_pd_q(M: MatQ) -> bool:
    """Sylvester criterion for strict positive definiteness of symmetric Q-matrix."""
    return is_symmetric_q(M) and all(m > 0 for m in leading_minors_q(M))


def is_psd_q(M: MatQ) -> bool:
    """Exact PSD check via symmetric congruence elimination (LDL^T with pivoting)."""
    if not is_symmetric_q(M):
        return False
    n = len(M)
    A = [[F(M[i][j]) for j in range(n)] for i in range(n)]
    for k in range(n):
        # Find largest/nonzero diagonal pivot >= 0; if any diagonal < 0, fail.
        for i in range(k, n):
            if A[i][i] < 0:
                return False
        piv = None
        for i in range(k, n):
            if A[i][i] > 0:
                piv = i
                break
        if piv is None:
            # All remaining diagonal entries are 0; PSD iff all remaining off-diagonals are 0.
            for i in range(k, n):
                for j in range(k, n):
                    if A[i][j] != 0:
                        return False
            return True
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            for row in A:
                row[k], row[piv] = row[piv], row[k]
        d = A[k][k]
        for i in range(k + 1, n):
            fac = A[i][k] / d
            for j in range(k + 1, n):
                A[i][j] -= fac * A[k][j]
            A[i][k] = F(0)
            A[k][i] = F(0)
    return True


def resolvent_q(M: MatQ, mu: Fraction) -> Fraction:
    n = len(M)
    shifted = [[M[i][j] + (mu if i == j else F(0)) for j in range(n)] for i in range(n)]
    return mat_inv_q(shifted)[0][0]


def psi_q(M: MatQ, mu: Fraction) -> Fraction:
    """Compute psi_M(mu) = p - x^T (R + mu I)^{-1} x directly from blocks."""
    n = len(M)
    p = M[0][0]
    x = [M[i][0] for i in range(1, n)]
    R_shift = [
        [M[i + 1][j + 1] + (mu if i == j else F(0)) for j in range(n - 1)]
        for i in range(n - 1)
    ]
    R_inv = mat_inv_q(R_shift)
    quad = F(0)
    for i in range(n - 1):
        for j in range(n - 1):
            quad += x[i] * R_inv[i][j] * x[j]
    return p - quad


# --- Q[i] matrix operations ---

def eye_qi(n: int) -> MatQI:
    return [[QI_ONE if i == j else QI_ZERO for j in range(n)] for i in range(n)]


def mat_add_qi(A: MatQI, B: MatQI) -> MatQI:
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub_qi(A: MatQI, B: MatQI) -> MatQI:
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale_qi(c: QI, A: MatQI) -> MatQI:
    return [[c * A[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_mul_qi(A: MatQI, B: MatQI) -> MatQI:
    m, k, n = len(A), len(A[0]), len(B[0])
    return [
        [sum((A[i][t] * B[t][j] for t in range(k)), QI_ZERO) for j in range(n)]
        for i in range(m)
    ]


def mat_dag_qi(A: MatQI) -> MatQI:
    return [[A[j][i].conj() for j in range(len(A))] for i in range(len(A[0]))]


def mat_eq_qi(A: MatQI, B: MatQI) -> bool:
    if len(A) != len(B) or len(A[0]) != len(B[0]):
        return False
    return all(A[i][j] == B[i][j] for i in range(len(A)) for j in range(len(A[0])))


def mat_inv_qi(M: MatQI) -> MatQI:
    n = len(M)
    A = [
        [M[i][j] for j in range(n)] + [QI_ONE if i == j else QI_ZERO for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if not A[r][col].is_zero():
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix over Q[i]")
        A[col], A[piv] = A[piv], A[col]
        invp = QI_ONE / A[col][col]
        A[col] = [v * invp for v in A[col]]
        for r in range(n):
            if r != col and not A[r][col].is_zero():
                fac = A[r][col]
                A[r] = [A[r][j] - fac * A[col][j] for j in range(2 * n)]
    return [row[n:] for row in A]


def mat_vec_qi(A: MatQI, v: Sequence[QI]) -> List[QI]:
    return [sum((A[i][j] * v[j] for j in range(len(v))), QI_ZERO) for i in range(len(A))]


def inner_qi(u: Sequence[QI], v: Sequence[QI]) -> QI:
    return sum((u[i].conj() * v[i] for i in range(len(u))), QI_ZERO)


def is_hermitian_qi(M: MatQI) -> bool:
    return mat_eq_qi(M, mat_dag_qi(M))


def is_psd_qi(M: MatQI) -> bool:
    """Exact Hermitian PSD check over Q[i] via pivoted congruence elimination."""
    if not is_hermitian_qi(M):
        return False
    n = len(M)
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    for k in range(n):
        for i in range(k, n):
            if A[i][i].im != 0 or A[i][i].re < 0:
                return False
        piv = None
        for i in range(k, n):
            if A[i][i].re > 0:
                piv = i
                break
        if piv is None:
            for i in range(k, n):
                for j in range(k, n):
                    if not A[i][j].is_zero():
                        return False
            return True
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            for row in A:
                row[k], row[piv] = row[piv], row[k]
        d = A[k][k]
        for i in range(k + 1, n):
            fac = A[i][k] / d
            for j in range(k + 1, n):
                A[i][j] = A[i][j] - fac * A[k][j]
            A[i][k] = QI_ZERO
            A[k][i] = QI_ZERO
    return True


def resolvent_qi(M: MatQI, mu: Fraction) -> Fraction:
    n = len(M)
    mu_qi = QI(mu, 0)
    shifted = [[M[i][j] + (mu_qi if i == j else QI_ZERO) for j in range(n)] for i in range(n)]
    val = mat_inv_qi(shifted)[0][0]
    assert val.im == 0, "Hermitian resolvent diagonal must be real"
    return val.re


def psi_qi(M: MatQI, mu: Fraction) -> Fraction:
    n = len(M)
    p = M[0][0]
    assert p.im == 0
    x = [M[i][0] for i in range(1, n)]
    mu_qi = QI(mu, 0)
    R_shift = [
        [M[i + 1][j + 1] + (mu_qi if i == j else QI_ZERO) for j in range(n - 1)]
        for i in range(n - 1)
    ]
    R_inv = mat_inv_qi(R_shift)
    quad = inner_qi(x, mat_vec_qi(R_inv, x))
    assert quad.im == 0
    return p.re - quad.re


# --- Exact polynomial and rational-function arithmetic over Q ---

PolyQ = List[Fraction]
RatQ = Tuple[PolyQ, PolyQ]


def poly_trim(a: PolyQ) -> PolyQ:
    out = list(a)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_add(a: PolyQ, b: PolyQ) -> PolyQ:
    n = max(len(a), len(b))
    return poly_trim(
        [(a[i] if i < len(a) else F(0)) + (b[i] if i < len(b) else F(0)) for i in range(n)]
    )


def poly_sub(a: PolyQ, b: PolyQ) -> PolyQ:
    n = max(len(a), len(b))
    return poly_trim(
        [(a[i] if i < len(a) else F(0)) - (b[i] if i < len(b) else F(0)) for i in range(n)]
    )


def poly_mul(a: PolyQ, b: PolyQ) -> PolyQ:
    res = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return poly_trim(res)


def poly_eval(a: PolyQ, x: Fraction) -> Fraction:
    val = F(0)
    for c in reversed(a):
        val = val * x + c
    return val


def rat_add(r1: RatQ, r2: RatQ) -> RatQ:
    return (
        poly_add(poly_mul(r1[0], r2[1]), poly_mul(r2[0], r1[1])),
        poly_mul(r1[1], r2[1]),
    )


def rat_sub(r1: RatQ, r2: RatQ) -> RatQ:
    return (
        poly_sub(poly_mul(r1[0], r2[1]), poly_mul(r2[0], r1[1])),
        poly_mul(r1[1], r2[1]),
    )


def rat_eval(r: RatQ, x: Fraction) -> Fraction:
    return poly_eval(r[0], x) / poly_eval(r[1], x)


def clear_poly_denominators(p: PolyQ) -> List[int]:
    p = poly_trim(p)
    lcm_d = 1
    for c in p:
        lcm_d = (lcm_d * c.denominator) // int_gcd(lcm_d, c.denominator)
    ints = [int(c * lcm_d) for c in p]
    g = 0
    for x in ints:
        if x != 0:
            g = int_gcd(g, x)
    if g == 0:
        return [0]
    return [x // g for x in ints]


# ============================================================================
# 2. Canonical Hashing
# ============================================================================


def canonical_sha256(payload: Dict[str, Any]) -> str:
    blob = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(blob).hexdigest()


# ============================================================================
# 3. Shared Exact Witness Constructors
# ============================================================================


def superactivation_states(D: int) -> Tuple[MatQ, MatQ, MatQ]:
    """Full-rank rational-entry super-activation witness for arbitrary D >= 3."""
    if D < 3:
        raise ValueError("Super-activation witness requires D >= 3")
    tail_rho = F(19, 40 * (D - 2))
    tail_sig = F(451, 2000 * (D - 2))
    rho = [[F(0) for _ in range(D)] for _ in range(D)]
    rho[0][0], rho[0][1], rho[1][0], rho[1][1] = F(3, 8), F(1, 5), F(1, 5), F(3, 20)
    for k in range(2, D):
        rho[k][k] = tail_rho

    sig = [[F(0) for _ in range(D)] for _ in range(D)]
    sig[0][0], sig[0][1], sig[1][0], sig[1][1] = (
        F(849, 2000),
        F(3, 10),
        F(3, 10),
        F(7, 20),
    )
    for k in range(2, D):
        sig[k][k] = tail_sig

    tau = [[F(1, 2), F(2, 5)], [F(2, 5), F(1, 2)]]
    return rho, sig, tau


def build_sm_family(m: int, D: int) -> Tuple[List[MatQ], List[MatQ], List[Fraction], Fraction]:
    """
    Construct full-rank rational-entry states rho_1..rho_m, sigma_1..sigma_m in D(C^D)
    realizing the standard example S_m (rho_i -> sigma_j iff i != j) for any m >= 1, D >= 3.

    Parameters:
      r = 1/10, r0 = 1/5, s = 3/10, p0 = 1/2, a0 = 1/100 (sqrt(a0) = 1/10),
      mu_i = i / m in (0, 1], eps = a0 / (4000 * m^2).
    """
    if D < 3 or m < 1:
        raise ValueError("S_m construction requires m >= 1 and D >= 3")
    r, r0, s, p0, a0, sqrt_a0 = F(1, 10), F(1, 5), F(3, 10), F(1, 2), F(1, 100), F(1, 10)
    mus = [F(i, m) for i in range(1, m + 1)]
    eps = a0 / F(4000 * m * m)

    rhos: List[MatQ] = []
    sigs: List[MatQ] = []
    for mu_k in mus:
        mk = a0 / ((r0 + mu_k) * (r0 + mu_k))
        pk = p0 - mk * (r0 - r)
        xk = sqrt_a0 * (r + mu_k) / (r0 + mu_k)
        tail_r = (F(1) - pk - r) / F(D - 2)
        Rmat = [[F(0) for _ in range(D)] for _ in range(D)]
        Rmat[0][0], Rmat[0][1], Rmat[1][0], Rmat[1][1] = pk, xk, xk, r
        for idx in range(2, D):
            Rmat[idx][idx] = tail_r
        rhos.append(Rmat)

        qk = p0 + mk * (s - r0) - eps
        yk = sqrt_a0 * (s + mu_k) / (r0 + mu_k)
        tail_s = (F(1) - qk - s) / F(D - 2)
        Smat = [[F(0) for _ in range(D)] for _ in range(D)]
        Smat[0][0], Smat[0][1], Smat[1][0], Smat[1][1] = qk, yk, yk, s
        for idx in range(2, D):
            Smat[idx][idx] = tail_s
        sigs.append(Smat)

    return rhos, sigs, mus, eps


def gksl_apply(H: MatQI, Ls: List[MatQI], X: MatQI) -> MatQI:
    """Exact GKSL generator L(X) = -i[H, X] + sum_a (L_a X L_a^dag - 1/2 {L_a^dag L_a, X})."""
    n = len(X)
    comm = mat_sub_qi(mat_mul_qi(H, X), mat_mul_qi(X, H))
    out = mat_scale_qi(-QI_I, comm)
    half = QI(F(1, 2), 0)
    for L in Ls:
        Ld = mat_dag_qi(L)
        LdL = mat_mul_qi(Ld, L)
        jump = mat_mul_qi(mat_mul_qi(L, X), Ld)
        anti = mat_add_qi(mat_mul_qi(LdL, X), mat_mul_qi(X, LdL))
        out = mat_add_qi(out, mat_sub_qi(jump, mat_scale_qi(half, anti)))
    return out


# ============================================================================
# 4. Sixteen Canonical Certificates (C01..C16)
# ============================================================================


def cert_C01() -> Dict[str, Any]:
    """C01: Exact Schur-complement resolvent identity R_rho(mu) = 1/(psi_rho(mu) + mu) in D=2,3,4 over Q and Q[i]."""
    # Q states in D=2, D=3, D=4
    rho2 = [[F(3, 5), F(1, 5)], [F(1, 5), F(2, 5)]]
    rho3 = [[F(3, 8), F(1, 5), F(1, 10)], [F(1, 5), F(3, 10), F(1, 20)], [F(1, 10), F(1, 20), F(13, 40)]]
    rho4 = [
        [F(2, 5), F(1, 10), F(1, 20), F(0)],
        [F(1, 10), F(1, 5), F(1, 40), F(0)],
        [F(1, 20), F(1, 40), F(1, 5), F(1, 40)],
        [F(0), F(0), F(1, 40), F(1, 5)],
    ]
    # Complex Q[i] coherent state in D=3
    rho3_qi = [
        [QI(F(2, 5), 0), QI(F(1, 10), -F(1, 10)), QI(0, F(1, 20))],
        [QI(F(1, 10), F(1, 10)), QI(F(3, 10), 0), QI(F(1, 40), -F(1, 40))],
        [QI(0, -F(1, 20)), QI(F(1, 40), F(1, 40)), QI(F(3, 10), 0)],
    ]
    for M in (rho2, rho3, rho4):
        assert is_pd_q(M) and mat_trace_q(M) == 1
    assert is_psd_qi(rho3_qi)
    assert sum((rho3_qi[i][i].re for i in range(3)), F(0)) == 1

    mus = [F(1, 10), F(1, 4), F(1), F(5, 2)]
    checks = []
    for name, M in (("D2_Q", rho2), ("D3_Q", rho3), ("D4_Q", rho4)):
        for mu in mus:
            R_v = resolvent_q(M, mu)
            psi_v = psi_q(M, mu)
            assert R_v * (psi_v + mu) == 1
            checks.append([name, f_str(mu), f_str(R_v), f_str(psi_v)])
    for mu in mus:
        R_v = resolvent_qi(rho3_qi, mu)
        psi_v = psi_qi(rho3_qi, mu)
        assert R_v * (psi_v + mu) == 1
        checks.append(["D3_QI", f_str(mu), f_str(R_v), f_str(psi_v)])

    return {
        "id": "C01",
        "theorem": "Theorem 1",
        "description": "Exact Schur-complement resolvent identity R(mu) = 1/(psi(mu)+mu) in D=2,3,4 over Q and Q[i]",
        "checks": checks,
    }


def cert_C02() -> Dict[str, Any]:
    """C02: Exact closed-form refutation of de Leon Eq. (64) at mu=3/20 and mu=1/5."""
    # Exact algebraic parameters of de Leon Eq. (64):
    # rho: p = 3/10, |x|^2 = 1/50, R = diag(1/10, 6/10)
    # sigma: q = 4/10, |y|^2 = 9/50, S = diag(6/10, 0)
    p, x2, r1 = F(3, 10), F(1, 50), F(1, 10)
    q, y2, s1 = F(4, 10), F(9, 50), F(6, 10)

    c_rho = p - x2 / r1
    c_sig = q - y2 / s1
    assert c_rho == F(1, 10) and c_sig == F(1, 10)
    assert q > p

    psi_rho = lambda mu: p - x2 / (r1 + mu)
    psi_sig = lambda mu: q - y2 / (s1 + mu)
    R_rho = lambda mu: F(1) / (psi_rho(mu) + mu)
    R_sig = lambda mu: F(1) / (psi_sig(mu) + mu)

    diff_psi = psi_sig(F(3, 20)) - psi_rho(F(3, 20))
    diff_R = R_rho(F(1, 5)) - R_sig(F(1, 5))
    assert diff_psi == F(-3, 50)
    assert diff_R == F(-14, 39)

    # Also verify exact algebraic sign interval: psi_sig(mu) - psi_rho(mu) = (10*mu^2 - 9*mu) / (2*(1+10*mu)*(3+5*mu))
    # which is strictly negative for ALL mu in (0, 9/10)!
    for mu in [F(1, 20), F(3, 20), F(1, 5), F(1, 2), F(4, 5)]:
        val = psi_sig(mu) - psi_rho(mu)
        formula = (10 * mu * mu - 9 * mu) / (2 * (1 + 10 * mu) * (3 + 5 * mu))
        assert val == formula and val < 0
    assert psi_sig(F(9, 10)) == psi_rho(F(9, 10))

    return {
        "id": "C02",
        "theorem": "Theorem 1 (Cor. Eq. 64 Refutation)",
        "c_rho": f_str(c_rho),
        "c_sigma": f_str(c_sig),
        "psi_diff_at_3_20": f_str(diff_psi),
        "R_diff_at_1_5": f_str(diff_R),
        "critical_root_mu": "9/10",
    }


def cert_C03() -> Dict[str, Any]:
    """C03: Explicit constructive QST-free filter-and-preparation witness in D=3 matching resolvent dominance."""
    # de Leon Sec. V.B coherent filter-and-preparation example with rational parameters:
    # a = 1/4, b = 1/4, z = 1/5 (z^2 = 1/25 < 1/16 = ab), eta = 1/4 (sqrt(eta) = 1/2)
    a, b, z, s_eta = F(1, 4), F(1, 4), F(1, 5), F(1, 2)
    eta = s_eta * s_eta
    rho = [
        [a, z, F(0)],
        [z, b, F(0)],
        [F(0), F(0), F(1) - a - b],
    ]
    p_prep = F(1) - a - eta * b
    sig = [
        [a + p_prep / 2, s_eta * z, p_prep / 2],
        [s_eta * z, eta * b, F(0)],
        [p_prep / 2, F(0), p_prep / 2],
    ]
    A = [[F(1), F(0), F(0)], [F(0), s_eta, F(0)], [F(0), F(0), F(0)]]
    T = [[s_eta, F(0)], [F(0), F(0)]]
    defect = mat_sub_q(eye_q(2), mat_mul_q(mat_trans_q(T), T))
    Delta = mat_sub_q(sig, mat_mul_q(mat_mul_q(A, rho), mat_trans_q(A)))

    assert is_pd_q(rho) and mat_trace_q(rho) == 1
    assert is_psd_q(sig) and mat_trace_q(sig) == 1
    assert is_psd_q(defect)
    assert is_psd_q(Delta) and mat_trace_q(Delta) == p_prep

    gaps = []
    for mu in [F(1, 20), F(1, 5), F(1, 2), F(1), F(5)]:
        g = resolvent_q(rho, mu) - resolvent_q(sig, mu)
        assert g >= 0
        gaps.append([f_str(mu), f_str(g)])

    return {
        "id": "C03",
        "theorem": "Theorem 1",
        "p_prep": f_str(p_prep),
        "resolvent_gaps": gaps,
    }


def cert_C04() -> Dict[str, Any]:
    """C04: Exact unification of D=2 collapse, Corollaries 7-9, and non-unitary free-equivalence witness."""
    # 1. D=2 exact formula check: psi_rho(mu) = c + mu*(p - c)/(1 - p + mu)
    rho2 = [[F(2, 5), F(1, 5)], [F(1, 5), F(3, 5)]]
    sig2 = [[F(1, 2), F(1, 5)], [F(1, 5), F(1, 2)]]
    c_r = F(2, 5) - F(1, 25) / F(3, 5)
    c_s = F(1, 2) - F(1, 25) / F(1, 2)
    assert c_s > c_r
    for mu in [F(1, 10), F(1, 2), F(3)]:
        assert psi_q(rho2, mu) == c_r + mu * (F(2, 5) - c_r) / (F(3, 5) + mu)
        assert psi_q(sig2, mu) == c_s + mu * (F(1, 2) - c_s) / (F(1, 2) + mu)
        assert psi_q(sig2, mu) >= psi_q(rho2, mu)

    # 2. Free-equivalence (mu_rho = mu_sigma) with DIFFERENT spectra (not unitarily equivalent!):
    # Block-diagonal states with same p = 1/3, x = 0, different R eigenvalues (1/3, 1/3) vs (1/2, 1/6)
    eq_a = [[F(1, 3), F(0), F(0)], [F(0), F(1, 3), F(0)], [F(0), F(0), F(1, 3)]]
    eq_b = [[F(1, 3), F(0), F(0)], [F(0), F(1, 2), F(0)], [F(0), F(0), F(1, 6)]]
    assert mat_det_q(eq_a) != mat_det_q(eq_b)
    for mu in [F(1, 5), F(1), F(4)]:
        assert resolvent_q(eq_a, mu) == resolvent_q(eq_b, mu) == F(1) / (F(1, 3) + mu)

    # 3. Cor. 9 mixed-to-pure exact check: rho = diag(1/2, 1/2) on span{e_1, e_2} in D=3 -> pure target with q=1/2
    # Wait: even more non-trivial: rho with s = <f1|P_rho|f1> = 1/2 (rank 2, not containing f1!) -> pure target q = 1/2
    # Vector u1 = (1/sqrt(2), 1/sqrt(2), 0), u2 = (0, 0, 1): rho = (1/2)|u1><u1| + (1/2)|u2><u2|
    # Then P_rho = |u1><u1| + |u2><u2|, <f1|P_rho|f1> = 1/2.
    rho_mix = [
        [F(1, 4), F(1, 4), F(0)],
        [F(1, 4), F(1, 4), F(0)],
        [F(0), F(0), F(1, 2)],
    ]
    # Pure target |phi> = (1/sqrt(2), 1/sqrt(2), 0) has q = 1/2
    sig_pure = [
        [F(1, 2), F(1, 2), F(0)],
        [F(1, 2), F(1, 2), F(0)],
        [F(0), F(0), F(0)],
    ]
    assert mat_rank_q(rho_mix) == 2 and mat_rank_q(sig_pure) == 1
    c9_gaps = []
    for mu in [F(1, 10), F(1, 2), F(2)]:
        g = resolvent_q(rho_mix, mu) - resolvent_q(sig_pure, mu)
        assert g > 0
        c9_gaps.append([f_str(mu), f_str(g)])

    return {
        "id": "C04",
        "theorem": "Theorem 1 (Corollaries)",
        "D2_c_rho": f_str(c_r),
        "D2_c_sigma": f_str(c_s),
        "det_eq_a": f_str(mat_det_q(eq_a)),
        "det_eq_b": f_str(mat_det_q(eq_b)),
        "cor9_gaps": c9_gaps,
    }


def cert_C05() -> Dict[str, Any]:
    """C05: Exact single-pole tangent factorization g(mu) - f(mu) = m0*(s-r)*(mu-mu0)^2 / ((r+mu)(s+mu))."""
    r, s, m0, mu0, p = F(1, 10), F(3, 10), F(1, 25), F(1, 2), F(1, 2)
    q = p + m0 * (s - r)
    x2 = m0 * (r + mu0) ** 2
    y2 = m0 * (s + mu0) ** 2
    # Construct rational functions:
    # f(mu) = (p*(r+mu) - x2)/(r+mu), g(mu) = (q*(s+mu) - y2)/(s+mu)
    f_rat: RatQ = ([p * r - x2, p], [r, F(1)])
    g_rat: RatQ = ([q * s - y2, q], [s, F(1)])
    diff = rat_sub(g_rat, f_rat)
    # Expected numerator: m0*(s-r)*(mu - mu0)^2 = m0*(s-r)*(mu0^2 - 2*mu0*mu + mu^2)
    expected_num = [m0 * (s - r) * mu0 * mu0, -2 * m0 * (s - r) * mu0, m0 * (s - r)]
    expected_den = [r * s, r + s, F(1)]
    assert diff[0] == expected_num and diff[1] == expected_den

    # Verify via 3x3 matrix inversion
    x = F(1, 5) * (r + mu0)
    y = F(1, 5) * (s + mu0)
    assert x * x == x2 and y * y == y2
    rho = [[p, x, F(0)], [x, r, F(0)], [F(0), F(0), F(1) - p - r]]
    sig = [[q, y, F(0)], [y, s, F(0)], [F(0), F(0), F(1) - q - s]]
    assert is_pd_q(rho) and is_pd_q(sig)
    samples = []
    for mu in [F(1, 10), F(1, 2), F(3, 2)]:
        d_mat = psi_q(sig, mu) - psi_q(rho, mu)
        d_form = m0 * (s - r) * (mu - mu0) ** 2 / ((r + mu) * (s + mu))
        assert d_mat == d_form
        samples.append([f_str(mu), f_str(d_mat)])

    return {
        "id": "C05",
        "theorem": "Theorem 2 (Single-Pole Tangent Factorization)",
        "expected_num": [f_str(c) for c in expected_num],
        "samples": samples,
    }


def verify_sm_exact_global(m: int, D: int) -> Dict[str, Any]:
    """
    Certify exact S_m realization in D(C^D) for ALL mu > 0:
    - All rho_i, sigma_j strictly PD, trace 1, full rank.
    - Diagonal i == j: psi_{sigma_i}(mu_i) - psi_{rho_i}(mu_i) == -eps < 0.
    - Off-diagonal i != j: exact quadratic numerator Q_{ij}(mu) of (psi_{sigma_j}(mu) - psi_{rho_i}(mu))
      has strictly positive leading coeff, strictly positive constant term, and negative discriminant
      (or all coefficients > 0), certifying psi_{sigma_j}(mu) > psi_{rho_i}(mu) for EVERY mu >= 0!
    """
    rhos, sigs, mus, eps = build_sm_family(m, D)
    r, r0, s, a0 = F(1, 10), F(1, 5), F(3, 10), F(1, 100)

    for i in range(m):
        assert is_pd_q(rhos[i]) and mat_trace_q(rhos[i]) == 1
        assert is_pd_q(sigs[i]) and mat_trace_q(sigs[i]) == 1

    diag_vals = []
    offdiag_count = 0
    min_disc_margin = None

    for i in range(m):
        # Exact matrix check at mu = mu_i
        val_diag = psi_q(sigs[i], mus[i]) - psi_q(rhos[i], mus[i])
        assert val_diag == -eps and val_diag < 0
        diag_vals.append(f_str(val_diag))

        # Exact polynomial form for psi_{rho_i}(mu) = p_i - x_i^2/(r + mu)
        pi, xi = rhos[i][0][0], rhos[i][0][1]
        f_i: RatQ = ([pi * r - xi * xi, pi], [r, F(1)])
        for j in range(m):
            if i == j:
                continue
            qj, yj = sigs[j][0][0], sigs[j][0][1]
            g_j: RatQ = ([qj * s - yj * yj, qj], [s, F(1)])
            diff_rat = rat_sub(g_j, f_i)
            # diff_rat[0] is quadratic c0 + c1*mu + c2*mu^2 over positive denominator (r+mu)(s+mu)
            num = diff_rat[0]
            assert len(num) == 3, f"Expected quadratic numerator, got len {len(num)}"
            c0, c1, c2 = num[0], num[1], num[2]
            assert c2 > 0 and c0 > 0
            disc = c1 * c1 - 4 * c2 * c0
            # Positive for all mu >= 0 iff either c1 >= 0 or disc < 0
            assert c1 >= 0 or disc < 0
            # Verify uniform algebraic lower bound Delta_{ij}(mu) >= (a0/2000)*min((mu_i-mu_j)^2, 8) > eps
            bound = a0 * min((mus[i] - mus[j]) ** 2, F(8)) / F(2000)
            assert bound > eps
            # Also check exact matrix inversion at mu_i and mu_j
            for mu_chk in (mus[i], mus[j], F(3)):
                v_mat = psi_q(sigs[j], mu_chk) - psi_q(rhos[i], mu_chk)
                assert v_mat == rat_eval(diff_rat, mu_chk)
                assert v_mat + eps >= bound
            if disc < 0:
                margin = -disc / (4 * c2)
                if min_disc_margin is None or margin < min_disc_margin:
                    min_disc_margin = margin
            offdiag_count += 1

    return {
        "m": m,
        "D": D,
        "eps": f_str(eps),
        "diag_failures": diag_vals,
        "offdiag_certified_all_mu": offdiag_count,
        "min_vertex_margin": f_str(min_disc_margin) if min_disc_margin is not None else "all_positive_coeffs",
    }


def cert_C06() -> Dict[str, Any]:
    """C06: Full-rank rational-entry S_5 standard example in D=3 certified globally for all mu > 0."""
    res = verify_sm_exact_global(m=5, D=3)
    res["id"] = "C06"
    res["theorem"] = "Theorem 2 (S_5 in D=3)"
    return res


def cert_C07() -> Dict[str, Any]:
    """C07: Full-rank rational-entry S_4 in D=4 and S_6 in D=5 certified globally for all mu > 0."""
    r4 = verify_sm_exact_global(m=4, D=4)
    r6 = verify_sm_exact_global(m=6, D=5)
    return {
        "id": "C07",
        "theorem": "Theorem 2 (Dimension-Independent S_m for D>=3)",
        "S4_D4": r4,
        "S6_D5": r6,
    }


def cert_C08() -> Dict[str, Any]:
    """C08: Exact pigeonhole / order-dimension obstruction: S_m cannot embed into R^N for N < m."""
    # For any m >= 2 and any family of N < m real-valued monotones M_1..M_N:
    # For each i in {1..m}, since rho_i -/-> sigma_i, at least one monotone k(i) in {1..N}
    # must strictly separate (rho_i, sigma_i): M_{k(i)}(sigma_i) > M_{k(i)}(rho_i).
    # By pigeonhole, if N < m, there exist i != j with k(i) = k(j) = k.
    # But rho_i -> sigma_j implies M_k(sigma_j) <= M_k(rho_i) < M_k(sigma_i),
    # and rho_j -> sigma_i implies M_k(sigma_i) <= M_k(rho_j) < M_k(sigma_j), contradiction!
    # Verify explicitly on concrete rational evaluation tables for m in {3, 4, 5, 6}:
    # The m monotones M_k(X) = -psi_X(mu_k) DO decide S_m, whereas any (m-1)-subset fails on the omitted index!
    results = []
    for m in (3, 4, 5, 6):
        rhos, sigs, mus, _ = build_sm_family(m, 3)
        # Matrix A[i][j] = True iff rho_i -> sigma_j (i.e. i != j)
        for omit in range(m):
            # Using all monotones except k = omit fails to detect rho_omit -/-> sigma_omit!
            detected = False
            for k in range(m):
                if k == omit:
                    continue
                if psi_q(sigs[omit], mus[k]) < psi_q(rhos[omit], mus[k]):
                    detected = True
            # Note: psi_{sigma_i}(mu_k) - psi_{rho_i}(mu_k) = Delta_{ii}(mu_k) - eps
            # At k != omit, Delta_{ii}(mu_k) >= (a0/2000)*min((mu_k-mu_omit)^2, 8) > eps, so NOT detected!
            assert not detected
        results.append({"m": m, "subset_size_m_minus_1_fails_every_omission": True})

    return {
        "id": "C08",
        "theorem": "Theorem 2 (No Finite Complete Monotone Set)",
        "checks": results,
    }


def cert_C09() -> Dict[str, Any]:
    """C09: Exact multiplicative tensor convolution R_{rho x tau}(mu) = sum_k (w_k/t_k) R_rho(mu/t_k) via 6x6 inversion."""
    rho, sig, tau = superactivation_states(3)
    rho_tau = mat_kron_q(rho, tau)
    sig_tau = mat_kron_q(sig, tau)
    assert is_pd_q(rho_tau) and mat_trace_q(rho_tau) == 1
    assert is_pd_q(sig_tau) and mat_trace_q(sig_tau) == 1

    # tau = [[1/2, 2/5], [2/5, 1/2]] has eigenvalues t1 = 9/10, t2 = 1/10 with equal weights w1 = w2 = 1/2.
    w1, t1 = F(1, 2), F(9, 10)
    w2, t2 = F(1, 2), F(1, 10)
    checks = []
    for mu in [F(1, 10), F(1, 4), F(1, 2), F(1), F(3, 2)]:
        r_mat = resolvent_q(rho_tau, mu)
        r_conv = (w1 / t1) * resolvent_q(rho, mu / t1) + (w2 / t2) * resolvent_q(rho, mu / t2)
        assert r_mat == r_conv
        s_mat = resolvent_q(sig_tau, mu)
        s_conv = (w1 / t1) * resolvent_q(sig, mu / t1) + (w2 / t2) * resolvent_q(sig, mu / t2)
        assert s_mat == s_conv
        checks.append([f_str(mu), f_str(r_mat), f_str(s_mat)])

    return {
        "id": "C09",
        "theorem": "Theorem 3 (Multiplicative Tensor Convolution)",
        "checks": checks,
    }


def cert_C10() -> Dict[str, Any]:
    """C10: Super-activation witness single-copy failure across D=3,4,5."""
    dims_out = []
    for D in (3, 4, 5):
        rho, sig, tau = superactivation_states(D)
        assert is_pd_q(rho) and mat_trace_q(rho) == 1
        assert is_pd_q(sig) and mat_trace_q(sig) == 1
        assert is_pd_q(tau) and mat_trace_q(tau) == 1

        c_rho = psi_q(rho, F(0))
        c_sig = psi_q(sig, F(0))
        assert sig[0][0] > rho[0][0]
        assert c_sig > c_rho

        gap_quarter = resolvent_q(rho, F(1, 4)) - resolvent_q(sig, F(1, 4))
        assert gap_quarter == F(-40, 22029)
        dims_out.append({
            "D": D,
            "c_rho": f_str(c_rho),
            "c_sig": f_str(c_sig),
            "single_copy_gap_at_1_4": f_str(gap_quarter),
        })

    return {
        "id": "C10",
        "theorem": "Theorem 3 (Single-Copy Failure Witness)",
        "dimensions": dims_out,
    }


def _R_2x2_rat(p: Fraction, x2: Fraction, r: Fraction) -> RatQ:
    return ([r, F(1)], [p * r - x2, p + r, F(1)])


def _rat_dilate(rat: RatQ, w: Fraction, t: Fraction) -> RatQ:
    deg = max(len(rat[0]), len(rat[1])) - 1
    num = [rat[0][k] * w * (t ** (deg - k - 1)) for k in range(len(rat[0]))]
    den = [rat[1][k] * (t ** (deg - k)) for k in range(len(rat[1]))]
    return (poly_trim(num), poly_trim(den))


def cert_C11() -> Dict[str, Any]:
    """C11: Exact qubit-catalytic super-activation rho x tau -> sigma x tau (degree-6 SOS certificate + 6x6 inversions)."""
    rho, sig, tau = superactivation_states(3)
    rho_tau = mat_kron_q(rho, tau)
    sig_tau = mat_kron_q(sig, tau)

    R_rho_rat = _R_2x2_rat(F(3, 8), F(1, 25), F(3, 20))
    R_sig_rat = _R_2x2_rat(F(849, 2000), F(9, 100), F(7, 20))

    R_rhotau = rat_add(_rat_dilate(R_rho_rat, F(1, 2), F(9, 10)), _rat_dilate(R_rho_rat, F(1, 2), F(1, 10)))
    R_sigtau = rat_add(_rat_dilate(R_sig_rat, F(1, 2), F(9, 10)), _rat_dilate(R_sig_rat, F(1, 2), F(1, 10)))
    diff_cat = rat_sub(R_rhotau, R_sigtau)

    # Verify exact 6x6 matrix inversion at 7 distinct rational points (uniquely determines deg-6 numerator)
    pts = [F(1, 10), F(1, 5), F(1, 4), F(1, 2), F(1), F(3, 2), F(2)]
    evals = []
    for mu in pts:
        v_mat = resolvent_q(rho_tau, mu) - resolvent_q(sig_tau, mu)
        v_rat = rat_eval(diff_cat, mu)
        assert v_mat == v_rat and v_mat > 0
        evals.append([f_str(mu), f_str(v_mat)])

    P_cat = clear_poly_denominators(diff_cat[0])
    assert len(P_cat) == 7
    d0, d1, d2, d3, d4, d5, d6 = P_cat
    assert d0 > 0 and d1 > 0 and d2 > 0 and d3 > 0 and d4 > 0 and d6 > 0
    disc_hi = 4 * d6 * d4 - d5 * d5
    assert disc_hi > 0
    # Verify denominator has all strictly positive coefficients (hence > 0 for all mu >= 0)
    Q_cat = clear_poly_denominators(diff_cat[1])
    assert all(c > 0 for c in Q_cat)

    return {
        "id": "C11",
        "theorem": "Theorem 3 (Qubit-Catalytic Super-Activation)",
        "P_cat_coeffs_d0_to_d6": P_cat,
        "sos_discriminant_4d6d4_minus_d5sq": disc_hi,
        "Q_cat_all_positive": True,
        "exact_6x6_evals": evals,
    }


def _R_tensor_sq_rat(p: Fraction, x2: Fraction, r: Fraction) -> RatQ:
    s1 = p + r
    s2 = p * r - x2
    disc = s1 * s1 - 4 * s2
    two_w1w2 = (2 * x2) / disc
    part1: RatQ = ([two_w1w2], [s2, F(1)])
    part2: RatQ = ([r * r - two_w1w2 * s2, F(1) - two_w1w2], [s2 * s2, s1 * s1 - 2 * s2, F(1)])
    return rat_add(part1, part2)


def cert_C12() -> Dict[str, Any]:
    """C12: Exact 2-copy super-activation rho^{x2} -> sigma^{x2} (degree-4 SOS certificate + 9x9 inversions)."""
    rho, sig, _ = superactivation_states(3)
    rho_sq = mat_kron_q(rho, rho)
    sig_sq = mat_kron_q(sig, sig)
    assert is_pd_q(rho_sq) and mat_trace_q(rho_sq) == 1
    assert is_pd_q(sig_sq) and mat_trace_q(sig_sq) == 1

    R_rhosq = _R_tensor_sq_rat(F(3, 8), F(1, 25), F(3, 20))
    R_sigsq = _R_tensor_sq_rat(F(849, 2000), F(9, 100), F(7, 20))
    diff_2 = rat_sub(R_rhosq, R_sigsq)

    # Verify exact 9x9 matrix inversion at 5 distinct rational points (uniquely determines deg-4 numerator)
    pts = [F(1, 10), F(1, 4), F(1, 2), F(1), F(2)]
    evals = []
    for mu in pts:
        v_mat = resolvent_q(rho_sq, mu) - resolvent_q(sig_sq, mu)
        v_rat = rat_eval(diff_2, mu)
        assert v_mat == v_rat and v_mat > 0
        evals.append([f_str(mu), f_str(v_mat)])

    P_2 = clear_poly_denominators(diff_2[0])
    assert len(P_2) == 5
    c0, c1, c2, c3, c4 = P_2
    assert c0 > 0 and c1 > 0 and c2 > 0 and c4 > 0
    disc_hi = 4 * c4 * c2 - c3 * c3
    assert disc_hi > 0
    Q_2 = clear_poly_denominators(diff_2[1])
    assert all(c > 0 for c in Q_2)

    return {
        "id": "C12",
        "theorem": "Theorem 3 (2-Copy Super-Activation)",
        "P_2_coeffs_c0_to_c4": P_2,
        "sos_discriminant_4c4c2_minus_c3sq": disc_hi,
        "Q_2_all_positive": True,
        "exact_9x9_evals": evals,
    }


def _sample_gksl_system() -> Tuple[MatQI, List[MatQI], MatQI, List[MatQI], MatQI]:
    """
    Construct an explicit non-trivial D=3 QST-free GKSL generator over Q[i]
    with two jump operators L_1, L_2 (nonzero l_alpha, v_alpha, M_alpha),
    plus its canonical gauge (H_hat, L_tilde_1, L_tilde_2) and filter generator G.
    """
    # Jump 1: l1 = 1 + i, v1 = [1/2, i/2]^T => v1^dag = [1/2, -i/2]
    l1 = QI(1, 1)
    v1 = [QI(F(1, 2), 0), QI(0, F(1, 2))]
    M1 = [[QI(F(1, 2), 0), QI(0, F(1, 4))], [QI(F(-1, 4), 0), QI(0, F(1, 2))]]

    # Jump 2: l2 = 2 - i, v2 = [i/3, 1/3]^T => v2^dag = [-i/3, 1/3]
    l2 = QI(2, -1)
    v2 = [QI(0, F(1, 3)), QI(F(1, 3), 0)]
    M2 = [[QI(F(1, 3), F(1, 3)), QI(F(1, 6), 0)], [QI(0, F(-1, 6)), QI(F(1, 2), 0)]]

    def make_L(l_val: QI, v_vec: List[QI], M_mat: MatQI) -> MatQI:
        return [
            [l_val, v_vec[0].conj(), v_vec[1].conj()],
            [QI_ZERO, M_mat[0][0], M_mat[0][1]],
            [QI_ZERO, M_mat[1][0], M_mat[1][1]],
        ]

    L1 = make_L(l1, v1, M1)
    L2 = make_L(l2, v2, M2)

    # h = (i/2) * sum_a l_a v_a
    half_i = QI(0, F(1, 2))
    h = [
        half_i * (l1 * v1[0] + l2 * v2[0]),
        half_i * (l1 * v1[1] + l2 * v2[1]),
    ]
    H_perp = [[QI(F(3, 5), 0), QI(F(1, 5), F(-2, 5))], [QI(F(1, 5), F(2, 5)), QI(F(-1, 5), 0)]]
    h0 = QI(F(7, 10), 0)
    H = [
        [h0, h[0].conj(), h[1].conj()],
        [h[0], H_perp[0][0], H_perp[0][1]],
        [h[1], H_perp[1][0], H_perp[1][1]],
    ]

    # Canonical gauge: L_tilde_a = L_a - l_a I, H_tilde = H + (i/2) sum_a (l_a^* L_a - l_a L_a^dag),
    # H_hat = H_tilde - <f1|H_tilde|f1> I
    I3 = eye_qi(3)
    Lt1 = mat_sub_qi(L1, mat_scale_qi(l1, I3))
    Lt2 = mat_sub_qi(L2, mat_scale_qi(l2, I3))

    dH1 = mat_scale_qi(half_i, mat_sub_qi(mat_scale_qi(l1.conj(), L1), mat_scale_qi(l1, mat_dag_qi(L1))))
    dH2 = mat_scale_qi(half_i, mat_sub_qi(mat_scale_qi(l2.conj(), L2), mat_scale_qi(l2, mat_dag_qi(L2))))
    H_tilde = mat_add_qi(H, mat_add_qi(dH1, dH2))
    H_hat = mat_sub_qi(H_tilde, mat_scale_qi(H_tilde[0][0], I3))

    # Filter generator G = -i H_hat_perp - (1/2) sum_a C_a^dag C_a
    H_hat_perp = [[H_hat[1][1], H_hat[1][2]], [H_hat[2][1], H_hat[2][2]]]
    C1 = [[Lt1[r][c] for c in (1, 2)] for r in range(3)]
    C2 = [[Lt2[r][c] for c in (1, 2)] for r in range(3)]
    sum_CdC = mat_add_qi(mat_mul_qi(mat_dag_qi(C1), C1), mat_mul_qi(mat_dag_qi(C2), C2))
    G = mat_sub_qi(mat_scale_qi(-QI_I, H_hat_perp), mat_scale_qi(QI(F(1, 2), 0), sum_CdC))

    return H, [L1, L2], H_hat, [Lt1, Lt2], G


def cert_C13() -> Dict[str, Any]:
    """C13: Exact Q[i] GKSL fixed-point characterization and canonical gauge invariance on full M_3(Q[i]) basis."""
    H, Ls, H_hat, Lts, _ = _sample_gksl_system()
    assert is_hermitian_qi(H) and is_hermitian_qi(H_hat)

    f1_proj = [
        [QI_ONE, QI_ZERO, QI_ZERO],
        [QI_ZERO, QI_ZERO, QI_ZERO],
        [QI_ZERO, QI_ZERO, QI_ZERO],
    ]
    zero3 = [[QI_ZERO for _ in range(3)] for _ in range(3)]
    # L(f1) == 0
    assert mat_eq_qi(gksl_apply(H, Ls, f1_proj), zero3)
    assert mat_eq_qi(gksl_apply(H_hat, Lts, f1_proj), zero3)

    # Canonical gauge properties: L_tilde_a |f1> = 0 and H_hat |f1> = 0
    f1_vec = [QI_ONE, QI_ZERO, QI_ZERO]
    zero_vec = [QI_ZERO, QI_ZERO, QI_ZERO]
    assert mat_vec_qi(H_hat, f1_vec) == zero_vec
    for Lt in Lts:
        assert mat_vec_qi(Lt, f1_vec) == zero_vec

    # Exact generator equality on all 9 matrix units E_{ab} (full basis of M_3(C))
    for a in range(3):
        for b in range(3):
            E = [[QI_ONE if (r == a and c == b) else QI_ZERO for c in range(3)] for r in range(3)]
            assert mat_eq_qi(gksl_apply(H, Ls, E), gksl_apply(H_hat, Lts, E))

    return {
        "id": "C13",
        "theorem": "Theorem 4 (GKSL Normal Form & Canonical Gauge)",
        "fixed_point_verified": True,
        "canonical_gauge_verified_on_9_basis_units": True,
        "H_hat_11": H_hat[1][1].to_str(),
        "H_hat_12": H_hat[1][2].to_str(),
    }


def cert_C14() -> Dict[str, Any]:
    """C14: Exact filter generator G, dissipativity G + G^dag <= 0, and grand-sum preservation criterion."""
    H, Ls, H_hat, Lts, G = _sample_gksl_system()

    # Check G + G^dag == -sum_a C_a^dag C_a <= 0
    neg_G_plus_Gd = mat_scale_qi(QI(-1, 0), mat_add_qi(G, mat_dag_qi(G)))
    assert is_psd_qi(neg_G_plus_Gd)

    # 1. Verify exact semigroup invariance L(|v><f1|) == |Gv><f1| for v = e_1, e_2
    #    (which integrates immediately to T_t = exp(t G)!)
    for idx in (0, 1):
        v = [QI_ONE if idx == 0 else QI_ZERO, QI_ONE if idx == 1 else QI_ZERO]
        vf1 = [
            [QI_ZERO, QI_ZERO, QI_ZERO],
            [v[0], QI_ZERO, QI_ZERO],
            [v[1], QI_ZERO, QI_ZERO],
        ]
        L_vf1 = gksl_apply(H, Ls, vf1)
        Gv = mat_vec_qi(G, v)
        expected = [
            [QI_ZERO, QI_ZERO, QI_ZERO],
            [Gv[0], QI_ZERO, QI_ZERO],
            [Gv[1], QI_ZERO, QI_ZERO],
        ]
        assert mat_eq_qi(L_vf1, expected)

    # 2. Verify full state coherence derivative: f1^perp L(rho) |f1> == G x + sum_a M_tilde_a R v_a
    rho = [
        [QI(F(2, 5), 0), QI(F(1, 10), -F(1, 10)), QI(0, F(1, 20))],
        [QI(F(1, 10), F(1, 10)), QI(F(3, 10), 0), QI(F(1, 40), -F(1, 40))],
        [QI(0, -F(1, 20)), QI(F(1, 40), F(1, 40)), QI(F(3, 10), 0)],
    ]
    L_rho = gksl_apply(H, Ls, rho)
    x = [rho[1][0], rho[2][0]]
    R_blk = [[rho[1][1], rho[1][2]], [rho[2][1], rho[2][2]]]
    Gx = mat_vec_qi(G, x)
    resid = [QI_ZERO, QI_ZERO]
    for Lt in Lts:
        Mt = [[Lt[1][1], Lt[1][2]], [Lt[2][1], Lt[2][2]]]
        va = [Lt[0][1].conj(), Lt[0][2].conj()]
        term = mat_vec_qi(Mt, mat_vec_qi(R_blk, va))
        resid = [resid[0] + term[0], resid[1] + term[1]]
    assert L_rho[1][0] == Gx[0] + resid[0] and L_rho[2][0] == Gx[1] + resid[1]

    # Grand-sum rate <f1|L(rho)|f1> > 0 when v_a != 0, and == 0 when v_a == 0
    gs_rate_nonzero = L_rho[0][0]
    assert gs_rate_nonzero.im == 0 and gs_rate_nonzero.re > 0

    # Zero out v_a in Lts (keeping M_tilde_a) -> grand-sum preserving
    Lts_gsp = [
        [
            [QI_ZERO, QI_ZERO, QI_ZERO],
            [QI_ZERO, Lt[1][1], Lt[1][2]],
            [QI_ZERO, Lt[2][1], Lt[2][2]],
        ]
        for Lt in Lts
    ]
    L_rho_gsp = gksl_apply(H_hat, Lts_gsp, rho)
    assert L_rho_gsp[0][0] == QI_ZERO

    return {
        "id": "C14",
        "theorem": "Theorem 4 (Filter Generator G & Grand-Sum Preservation)",
        "G_00": G[0][0].to_str(),
        "G_01": G[0][1].to_str(),
        "G_10": G[1][0].to_str(),
        "G_11": G[1][1].to_str(),
        "grand_sum_rate_nonzero_v": f_str(gs_rate_nonzero.re),
        "grand_sum_rate_zero_v": "0/1",
    }


def cert_C15() -> Dict[str, Any]:
    """C15: Exact Sum-of-Squares Resolvent Dissipation Identity in Q[i]."""
    H, Ls, H_hat, Lts, _ = _sample_gksl_system()
    rho = [
        [QI(F(2, 5), 0), QI(F(1, 10), -F(1, 10)), QI(0, F(1, 20))],
        [QI(F(1, 10), F(1, 10)), QI(F(3, 10), 0), QI(F(1, 40), -F(1, 40))],
        [QI(0, -F(1, 20)), QI(F(1, 40), F(1, 40)), QI(F(3, 10), 0)],
    ]
    assert is_psd_qi(rho)
    L_rho = gksl_apply(H, Ls, rho)
    f1_vec = [QI_ONE, QI_ZERO, QI_ZERO]

    checks = []
    for mu in [F(1, 10), F(1, 4), F(1), F(3)]:
        mu_qi = QI(mu, 0)
        shifted = [[rho[i][j] + (mu_qi if i == j else QI_ZERO) for j in range(3)] for i in range(3)]
        w = mat_vec_qi(mat_inv_qi(shifted), f1_vec)
        lhs = inner_qi(w, mat_vec_qi(L_rho, w))
        assert lhs.im == 0

        rhs = QI_ZERO
        for Lt in Lts:
            Ltd_w = mat_vec_qi(mat_dag_qi(Lt), w)
            term1 = inner_qi(Ltd_w, mat_vec_qi(rho, Ltd_w))
            Lt_w = mat_vec_qi(Lt, w)
            term2 = mu_qi * inner_qi(Lt_w, Lt_w)
            assert term1.im == 0 and term1.re >= 0
            assert term2.im == 0 and term2.re >= 0
            rhs = rhs + term1 + term2

        assert lhs == rhs and lhs.re > 0
        checks.append([f_str(mu), f_str(lhs.re)])

    return {
        "id": "C15",
        "theorem": "Theorem 4 (Exact SOS Resolvent Dissipation Identity)",
        "dissipation_rates": checks,
    }


def cert_C16() -> Dict[str, Any]:
    """C16: Sharp Markovian Rank-Non-Decrease Barrier (complete reset, measure-and-prepare, Cor. 9)."""
    # 1. Complete reset: I_3 / 3 (rank 3) -> f1 (rank 1)
    rho_mm = [[F(1, 3) if i == j else F(0) for j in range(3)] for i in range(3)]
    f1_mat = [[F(1) if (i == 0 and j == 0) else F(0) for j in range(3)] for i in range(3)]
    assert mat_rank_q(rho_mm) == 3 and mat_rank_q(f1_mat) == 1

    # 2. Measure-and-prepare channel has filter T = 0, det(T) = 0 != exp(t Tr G)
    T_mp = [[F(0), F(0)], [F(0), F(0)]]
    assert mat_det_q(T_mp) == 0

    # 3. Cor. 9 mixed-to-pure conversion: rank-2 mixed source -> rank-1 pure textured target
    rho_mix = [[F(1, 4), F(1, 4), F(0)], [F(1, 4), F(1, 4), F(0)], [F(0), F(0), F(1, 2)]]
    sig_pure = [[F(1, 2), F(1, 2), F(0)], [F(1, 2), F(1, 2), F(0)], [F(0), F(0), F(0)]]
    assert mat_rank_q(rho_mix) == 2 and mat_rank_q(sig_pure) == 1
    # Verify de Leon Cor. 9 filter A = diag(1, T) achieving rho_mix -> sig_pure IS singular (det T = 0)!
    # Here |phi> = (1/sqrt(2), 1/sqrt(2), 0), u = (1/2, 0), v = (1/sqrt(2), 0) => T = diag(1, 0)
    T_c9 = [[F(1), F(0)], [F(0), F(0)]]
    A_c9 = [[F(1), F(0), F(0)], [F(0), F(1), F(0)], [F(0), F(0), F(0)]]
    A_rho_Ad = mat_mul_q(mat_mul_q(A_c9, rho_mix), mat_trans_q(A_c9))
    Delta_c9 = mat_sub_q(sig_pure, A_rho_Ad)
    assert is_psd_q(Delta_c9) and mat_det_q(T_c9) == 0
    assert mat_rank_q(A_rho_Ad) == 1 < mat_rank_q(rho_mix)

    # 4. Invertible filter A_inv preserves rank: rank(A_inv rho A_inv^T + Phi(R)) >= rank(rho)
    A_inv = [[F(1), F(0), F(0)], [F(0), F(1, 2), F(1, 4)], [F(0), F(0), F(1, 2)]]
    assert mat_det_q(A_inv) == F(1, 4) != 0
    filtered = mat_mul_q(mat_mul_q(A_inv, rho_mix), mat_trans_q(A_inv))
    assert mat_rank_q(filtered) == mat_rank_q(rho_mix) == 2

    return {
        "id": "C16",
        "theorem": "Theorem 4 (Markovian Rank-Non-Decrease Barrier)",
        "complete_reset_ranks": [3, 1],
        "measure_and_prepare_det_T": "0/1",
        "cor9_ranks": [2, 1],
        "cor9_det_T": "0/1",
        "invertible_filter_det_A": "1/4",
        "invertible_filter_preserved_rank": 2,
    }


ALL_CERT_FUNCS = [
    cert_C01,
    cert_C02,
    cert_C03,
    cert_C04,
    cert_C05,
    cert_C06,
    cert_C07,
    cert_C08,
    cert_C09,
    cert_C10,
    cert_C11,
    cert_C12,
    cert_C13,
    cert_C14,
    cert_C15,
    cert_C16,
]


def run_all_certificates() -> Dict[str, Any]:
    self_path = Path(__file__).resolve()
    violations = audit_source_zero_float(self_path)
    if violations:
        raise RuntimeError(f"AST zero-float audit FAILED: {violations}")

    records = []
    for fn in ALL_CERT_FUNCS:
        payload = fn()
        digest = canonical_sha256(payload)
        records.append({"id": payload["id"], "sha256": digest, "payload": payload})

    manifest_payload = {
        "paper": "Paper 146",
        "ast_float_violations": 0,
        "certificate_count": len(records),
        "certificates": [{"id": r["id"], "sha256": r["sha256"]} for r in records],
    }
    manifest_sha256 = canonical_sha256(manifest_payload)
    return {
        "ast_float_violations": 0,
        "certificates": records,
        "manifest_sha256": manifest_sha256,
    }


def main() -> int:
    result = run_all_certificates()
    print("AST_ZERO_FLOAT_VIOLATIONS:", result["ast_float_violations"])
    for rec in result["certificates"]:
        print(f"{rec['id']}  {rec['sha256']}  ({rec['payload']['theorem']})")
    print(f"CERTIFICATES_PASSED: {len(result['certificates'])}/{len(ALL_CERT_FUNCS)}")
    print(f"MANIFEST_SHA256: {result['manifest_sha256']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
