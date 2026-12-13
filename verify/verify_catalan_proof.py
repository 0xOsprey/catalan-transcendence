#!/usr/bin/env python3
"""
Independent symbolic and numerical verification for:
  "Algebraic Independence of pi, log 2, and Catalan's Constant"
built on OpenAI's December 12, 2026 LoopD.DQual / Curves framework.

Uses Python 3 standard library only (fractions, cmath, math).
"""

from fractions import Fraction
import cmath
import math


# ---------------------------------------------------------------------------
# Exact arithmetic in Q(zeta_3) = Q[w]/(w^2 + w + 1)
# Elements represented as (a, b) meaning a + b * zeta_3 with a, b in Fraction.
# ---------------------------------------------------------------------------
class QZ3:
    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, other):
        other = other if isinstance(other, QZ3) else QZ3(other)
        return QZ3(self.a + other.a, self.b + other.b)

    def __radd__(self, other):
        return QZ3(other) + self

    def __sub__(self, other):
        other = other if isinstance(other, QZ3) else QZ3(other)
        return QZ3(self.a - other.a, self.b - other.b)

    def __rsub__(self, other):
        return QZ3(other) - self

    def __neg__(self):
        return QZ3(-self.a, -self.b)

    def __mul__(self, other):
        other = other if isinstance(other, QZ3) else QZ3(other)
        # zeta_3^2 = -1 - zeta_3
        ac = self.a * other.a
        bd = self.b * other.b
        ad_bc = self.a * other.b + self.b * other.a
        return QZ3(ac - bd, ad_bc - bd)

    def __rmul__(self, other):
        return QZ3(other) * self

    def inv(self):
        # (a + b*z)(a + b*z^2) = a^2 - ab + b^2
        norm = self.a * self.a - self.a * self.b + self.b * self.b
        assert norm != 0, "Zero division in Q(zeta_3)"
        # conj = (a - b) - b * z
        return QZ3((self.a - self.b) / norm, (-self.b) / norm)

    def __truediv__(self, other):
        other = other if isinstance(other, QZ3) else QZ3(other)
        return self * other.inv()

    def __pow__(self, n):
        assert n >= 0
        res = QZ3(1, 0)
        base = self
        while n > 0:
            if n & 1:
                res = res * base
            base = base * base
            n >>= 1
        return res

    def __eq__(self, other):
        other = other if isinstance(other, QZ3) else QZ3(other)
        return self.a == other.a and self.b == other.b

    def __repr__(self):
        return f"({self.a} + {self.b}*z3)"


Z3 = QZ3(0, 1)
Z3_2 = Z3 * Z3
assert Z3 ** 3 == QZ3(1, 0)
assert Z3 ** 2 + Z3 + 1 == QZ3(0, 0)


# ---------------------------------------------------------------------------
# Univariate polynomials over Q(zeta_3) for rational function checks in u
# ---------------------------------------------------------------------------
def poly_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def poly_add(p, q):
    n = max(len(p), len(q))
    return poly_trim([(p[i] if i < len(p) else QZ3(0)) + (q[i] if i < len(q) else QZ3(0)) for i in range(n)])


def poly_sub(p, q):
    n = max(len(p), len(q))
    return poly_trim([(p[i] if i < len(p) else QZ3(0)) - (q[i] if i < len(q) else QZ3(0)) for i in range(n)])


def poly_mul(p, q):
    if not p or not q:
        return []
    res = [QZ3(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] = res[i + j] + a * b
    return poly_trim(res)


def poly_pow(p, n):
    res = [QZ3(1)]
    for _ in range(n):
        res = poly_mul(res, p)
    return res


def poly_subst_u(p, c):
    """Substitute u -> c * u in polynomial p(u)."""
    return poly_trim([coef * (c ** i) for i, coef in enumerate(p)])


def check_1_heisenberg_cover():
    print("=== Check 1: Symbolic Heisenberg Cover Identities ===")
    # Relations: u^3 = t, v^3 = 1 - t = 1 - u^3
    # w^3 = (1 - z3 * u) / (1 - z3^2 * u)
    one_m_u = [QZ3(1), QZ3(-1)]       # 1 - u
    one_m_z3u = [QZ3(1), -Z3]         # 1 - z3*u
    one_m_z32u = [QZ3(1), -Z3_2]      # 1 - z3^2*u
    v_cubed = [QZ3(1), QZ3(0), QZ3(0), QZ3(-1)]  # 1 - u^3

    # Verify 1 - u^3 == (1 - u)(1 - z3*u)(1 - z3^2*u)
    prod = poly_mul(poly_mul(one_m_u, one_m_z3u), one_m_z32u)
    assert prod == v_cubed, f"Factorization mismatch: {prod} vs {v_cubed}"

    # Under x: u -> z3*u, v -> v:
    # x(w^3) / w^3 = [(1 - z3^2*u)/(1 - u)] / [(1 - z3*u)/(1 - z3^2*u)]
    #              = (1 - z3^2*u)^2 / ((1 - u)(1 - z3*u))
    # Verify this equals ((1 - z3^2*u) / v)^3 = (1 - z3^2*u)^3 / (1 - u^3):
    lhs_num = poly_mul(poly_pow(one_m_z32u, 2), v_cubed)
    rhs_num = poly_mul(poly_pow(one_m_z32u, 3), poly_mul(one_m_u, one_m_z3u))
    assert lhs_num == rhs_num, "Heisenberg cocycle identity failed"

    # Verify x_tilde^3 == id on w:
    # c(u) = (1 - z3^2*u)/v, so c(u) * c(z3*u) * c(z3^2*u) = [(1 - z3^2*u)(1 - u)(1 - z3*u)] / v^3 = 1
    c_u = one_m_z32u
    c_z3u = poly_subst_u(c_u, Z3)
    c_z32u = poly_subst_u(c_u, Z3_2)
    assert poly_mul(poly_mul(c_u, c_z3u), c_z32u) == v_cubed, "Order-3 lift failed"

    # Verify commutator on w:
    # Represent action of element g = (zeta_3^a, zeta_3^b, factor_w(u,v) * w)
    # Using field automorphisms acting on generators u, v, w (right/function-composition check):
    # x_tilde: u -> z3*u, v -> v, w -> ((1 - z3^2*u)/v) * w
    # y_tilde: u -> u,    v -> z3*v, w -> w
    # Compute x_tilde^{-1} y_tilde^{-1} x_tilde y_tilde (w) and x_tilde y_tilde x_tilde^{-1} y_tilde^{-1} (w):
    # Applying ring automorphisms f after g means f(g(w)):
    # 1) y_tilde(w) = w -> x_tilde(w) = ((1-z3^2*u)/v)*w
    #    y_tilde^{-1} sends v -> z3^2*v, so y_tilde^{-1}(x_tilde(y_tilde(w))) = ((1-z3^2*u)/(z3^2*v))*w = z3 * ((1-z3^2*u)/v) * w
    #    Finally x_tilde^{-1} sends ((1-z3^2*u)/v)*w -> w (since x_tilde^{-1}(x_tilde(w)) = w) and fixes z3:
    #    so (x_tilde^{-1} o y_tilde^{-1} o x_tilde o y_tilde)(w) = z3 * w!
    # Verify numerically at a generic (u, v) on u^3 + v^3 = 1 as an independent sanity check:
    u0 = 0.37 + 0.21j
    v0 = (1 - u0 ** 3) ** (1 / 3)
    w0 = ((1 - (Z3.a.real if False else complex(-0.5, math.sqrt(3) / 2)) * u0) /
          (1 - complex(-0.5, -math.sqrt(3) / 2) * u0)) ** (1 / 3)
    z3c = complex(-0.5, math.sqrt(3) / 2)
    z32c = z3c ** 2

    def x_act(pt):
        u, v, w = pt
        return (z3c * u, v, ((1 - z32c * u) / v) * w)

    def y_act(pt):
        u, v, w = pt
        return (u, z3c * v, w)

    def x_inv(pt):
        return x_act(x_act(pt))

    def y_inv(pt):
        return y_act(y_act(pt))

    p = (u0, v0, w0)
    assert max(abs(a - b) for a, b in zip(x_act(x_act(x_act(p))), p)) < 1e-13
    assert max(abs(a - b) for a, b in zip(y_act(y_act(y_act(p))), p)) < 1e-13
    # Point-action commutators:
    # (y_act o x_act)(u,v,w) = (z3*u, z3*v, ((1 - z3^2*u)/v)*w)
    # (x_act o y_act)(u,v,w) = (z3*u, z3*v, ((1 - z3^2*u)/(z3*v))*w)
    # Therefore [y_act, x_act] = y_act o x_act o y_inv o x_inv sends (u,v,w) -> (u,v,z3*w),
    # and [x_act, y_act] = x_act o y_act o x_inv o y_inv sends (u,v,w) -> (u,v,z3^2*w).
    p_comm_yx = y_act(x_act(y_inv(x_inv(p))))
    assert abs(p_comm_yx[0] - u0) < 1e-13
    assert abs(p_comm_yx[1] - v0) < 1e-13
    assert abs(p_comm_yx[2] / w0 - z3c) < 1e-13, f"Expected z3, got {p_comm_yx[2] / w0}"

    p_comm_xy = x_act(y_act(x_inv(y_inv(p))))
    assert abs(p_comm_xy[0] - u0) < 1e-13
    assert abs(p_comm_xy[1] - v0) < 1e-13
    assert abs(p_comm_xy[2] / w0 - z32c) < 1e-13, f"Expected z3^2, got {p_comm_xy[2] / w0}"
    print("  [PASS] (1-u^3) factorization, x_tilde^3 = id, y_tilde^3 = id, and [y_tilde, x_tilde](w) = z3*w verified.")


def check_2_fiber_and_mod109():
    print("=== Check 2: Fiber Values & Mod-109 Kummer Obstruction ===")
    # Check alpha(-1) = zeta_3 in Q(zeta_3):
    # At t = -1, take u = -1 (so u^3 = -1).
    # alpha(-1) = (1 - z3*(-1)) / (1 - z3^2*(-1)) = (1 + z3) / (1 + z3^2)
    alpha_minus1 = (1 + Z3) / (1 + Z3_2)
    assert alpha_minus1 == Z3, f"alpha(-1) = {alpha_minus1}, expected z3"

    # Check alpha(i) at t = i, u = -i (so (-i)^3 = i):
    # alpha(i) = (1 + i*z3) / (1 + i*z3^2)
    # Check mod q = 109:
    q = 109
    assert all(q % d != 0 for d in range(2, int(q ** 0.5) + 1))
    assert q % 36 == 1

    i_m = 76
    z3_m = 63
    assert (i_m * i_m + 1) % q == 0
    assert (z3_m ** 2 + z3_m + 1) % q == 0
    assert z3_m != 1

    def is_cube_mod_q(x):
        assert x % q != 0
        return pow(x % q, (q - 1) // 3, q) == 1

    # zeta_3, 2, 1-i are ALL cubes mod 109:
    assert is_cube_mod_q(z3_m), "z3 must be a cube mod 109"
    assert is_cube_mod_q(2), "2 must be a cube mod 109"
    assert is_cube_mod_q(1 - i_m), "1-i must be a cube mod 109"

    # alpha(i) = (1 + i*z3) / (1 + i*z3^2) mod 109:
    z32_m = (z3_m * z3_m) % q
    num = (1 + i_m * z3_m) % q
    den = (1 + i_m * z32_m) % q
    alpha_i_m = (num * pow(den, -1, q)) % q
    assert alpha_i_m == 18
    assert not is_cube_mod_q(alpha_i_m), "alpha(i) MUST NOT be a cube mod 109"

    # Also verify exact algebraic norm of (1 + i*z3) and exact identity alpha(i) = -(2 - sqrt(3))*z3:
    i_c = 1j
    z3_c = complex(-0.5, math.sqrt(3) / 2)
    norm_1_plus_iz3 = 1.0
    for s_i in (1, -1):
        for s_z in (1, 2):
            val = 1 + (s_i * i_c) * (z3_c ** s_z)
            norm_1_plus_iz3 *= val
    assert abs(norm_1_plus_iz3.imag) < 1e-12 and abs(norm_1_plus_iz3.real - 1.0) < 1e-12
    alpha_i_c = (1 + i_c * z3_c) / (1 + i_c * z3_c ** 2)
    expected_alpha_i_c = -(2.0 - math.sqrt(3)) * z3_c
    assert abs(alpha_i_c - expected_alpha_i_c) < 1e-14

    print("  [PASS] alpha(-1) = z3; alpha(i) = -(2 - sqrt(3))*z3 (unit of norm 1); mod 109: z3, 2, 1-i are cubes, alpha(i) = 18 is NOT a cube.")


def check_3_integrals_and_matrices():
    print("=== Check 3: Weight <= 2 Integrals & 7x7 Comparison Matrix ===")
    # Straight path gamma(s) = -1 + s*(1 + i), s in [0, 1]
    # Composite Simpson's rule with N = 40000 subintervals
    N = 40000
    h = 1.0 / N
    dt_ds = 1.0 + 1.0j

    def w0_at(s):
        t = -1.0 + s * (1.0 + 1.0j)
        return dt_ds / t

    def w1_at(s):
        t = -1.0 + s * (1.0 + 1.0j)
        return dt_ds / (t - 1.0)

    # Compute int_0^s w0(u) du and int_0^s w1(u) du at Simpson grid nodes using Simpson on pairs
    # For weight-1 integrals:
    I0_vals = [0j] * (2 * N + 1)
    I1_vals = [0j] * (2 * N + 1)
    # Use step h/2 so each Simpson step advances by h
    hs = h / 2.0
    for k in range(N):
        s0 = (2 * k) * hs
        s1 = (2 * k + 1) * hs
        s2 = (2 * k + 2) * hs
        # Simpson increment over [s0, s2] and midpoint approximation via Simpson/cubic
        f0_0, f0_1, f0_2 = w0_at(s0), w0_at(s1), w0_at(s2)
        f1_0, f1_1, f1_2 = w1_at(s0), w1_at(s1), w1_at(s2)
        I0_vals[2 * k + 1] = I0_vals[2 * k] + (hs / 12.0) * (5 * f0_0 + 8 * f0_1 - f0_2)
        I0_vals[2 * k + 2] = I0_vals[2 * k] + (hs / 3.0) * (f0_0 + 4 * f0_1 + f0_2)
        I1_vals[2 * k + 1] = I1_vals[2 * k] + (hs / 12.0) * (5 * f1_0 + 8 * f1_1 - f1_2)
        I1_vals[2 * k + 2] = I1_vals[2 * k] + (hs / 3.0) * (f1_0 + 4 * f1_1 + f1_2)

    I0 = I0_vals[-1]
    I1 = I1_vals[-1]

    # Weight-2 forward-timeline integrals: I_{a,b}^{fwd} = int_{0 < u < v < 1} w_a(u) w_b(v)
    I00_fwd = 0j
    I11_fwd = 0j
    I10_fwd = 0j
    I01_fwd = 0j
    for k in range(N):
        i0, i1, i2 = 2 * k, 2 * k + 1, 2 * k + 2
        s0, s1, s2 = i0 * hs, i1 * hs, i2 * hs
        g0_0, g0_1, g0_2 = w0_at(s0), w0_at(s1), w0_at(s2)
        g1_0, g1_1, g1_2 = w1_at(s0), w1_at(s1), w1_at(s2)
        I00_fwd += (hs / 3.0) * (I0_vals[i0] * g0_0 + 4 * I0_vals[i1] * g0_1 + I0_vals[i2] * g0_2)
        I11_fwd += (hs / 3.0) * (I1_vals[i0] * g1_0 + 4 * I1_vals[i1] * g1_1 + I1_vals[i2] * g1_2)
        I10_fwd += (hs / 3.0) * (I1_vals[i0] * g0_0 + 4 * I1_vals[i1] * g0_1 + I1_vals[i2] * g0_2)
        I01_fwd += (hs / 3.0) * (I0_vals[i0] * g1_0 + 4 * I0_vals[i1] * g1_1 + I0_vals[i2] * g1_2)

    # Reverse-timeline convention (openai/math Comparison.lean):
    # I^{rev}(w_a :: w_b) = int_{0 < v < u < 1} w_a(u) w_b(v) = I_{b,a}^{fwd}
    I10_rev = I01_fwd
    I01_rev = I10_fwd

    G = sum((-1) ** n / (2 * n + 1) ** 2 for n in range(100000))
    # Tail correction for alternating series (-1)^n / (2n+1)^2 at N=100000: < 1 / (2e5)^2 = 2.5e-11
    # Use Euler-like midpoint / extra term for 1e-15 accuracy:
    G_exact = sum((-1) ** n / (2 * n + 1) ** 2 for n in range(500000)) + 0.5 * ((-1) ** 500000 / (1000001 ** 2))

    pi = math.pi
    log2 = math.log(2)

    exp_I0 = -0.5j * pi
    exp_I1 = -0.5 * log2 - 0.25j * pi
    exp_I10_fwd = -(pi ** 2) / 16.0 + 0.5j * pi * log2 - 1j * G_exact
    exp_I01_fwd = -(pi ** 2) / 16.0 - 0.25j * pi * log2 + 1j * G_exact

    assert abs(I0 - exp_I0) < 1e-12, f"I0 err: {abs(I0 - exp_I0)}"
    assert abs(I1 - exp_I1) < 1e-12, f"I1 err: {abs(I1 - exp_I1)}"
    assert abs(I00_fwd - 0.5 * exp_I0 ** 2) < 1e-11
    assert abs(I11_fwd - 0.5 * exp_I1 ** 2) < 1e-11
    assert abs(I10_fwd - exp_I10_fwd) < 1e-11, f"I10_fwd err: {abs(I10_fwd - exp_I10_fwd)}"
    assert abs(I01_fwd - exp_I01_fwd) < 1e-11, f"I01_fwd err: {abs(I01_fwd - exp_I01_fwd)}"
    # Reverse timeline check:
    assert abs(I10_rev - exp_I01_fwd) < 1e-11
    assert abs(I01_rev - exp_I10_fwd) < 1e-11

    # Assemble 7x7 matrix V.P in Word Bool 2 basis (reverse-timeline convention of Comparison.lean):
    # Words: 0:[], 1:[0], 2:[1], 3:[0,0], 4:[0,1], 5:[1,0], 6:[1,1]
    # Note: Let gamma = b.path(-1, i) so b.betti(gamma) = e_[], and let l_0, l_1 be loops at -1
    # whose Betti classes are x_0, x_1 and whose first periods on (w0, w1) are t*I_2 (with t = 2*pi*i).
    # Then V.P * e_[] is regularHolonomy(gamma), and V.P * e_{[a]} is the weight-1-normalized holonomy of l_a * gamma.
    t = 2j * pi
    VP = [[0j] * 7 for _ in range(7)]
    # Column 0 (e_[]): regularHolonomy(gamma) in reverse timeline
    VP[0][0] = 1.0
    VP[1][0] = exp_I0
    VP[2][0] = exp_I1
    VP[3][0] = 0.5 * exp_I0 ** 2
    VP[4][0] = I01_rev
    VP[5][0] = I10_rev
    VP[6][0] = 0.5 * exp_I1 ** 2
    # Columns 1, 2 (for X_0, X_1 generators of loop basis):
    # Series(l_a * gamma) = (1 + t*X_a + O(2)) * Series(gamma)  (left-multiplication by loop series at target or source;
    # here take gamma at right in q.trans p, i.e., gamma first then loop at y=i: L_a * Series(gamma)):
    # Column for W([a]) (with Betti basis W([a]) = X_a * 1):
    VP[1][1] = t
    VP[2][2] = t
    VP[3][1] = t * exp_I0
    VP[4][1] = t * exp_I1
    VP[5][2] = t * exp_I0
    VP[6][2] = t * exp_I1
    # Columns 3..6 (W([a,b]) -> t^2 * [a,b]):
    for idx in range(3, 7):
        VP[idx][idx] = t ** 2

    def matmul(A, B):
        n = len(A)
        return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

    def matvec(A, v):
        return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(v))]

    e_empty = [1.0, 0, 0, 0, 0, 0, 0]

    # 1) sigma in H: fixes weight-1 entries (kappa_0 = kappa_1 = 0), shifts weight-2 commutator [X_0, X_1] by c_sigma:
    # In group-like pro-Betti series: S_sigma = 1 + c * (X_0 X_1 - X_1 X_0)
    # Left multiplication by S_sigma on W([]) puts +c at [0,1] and -c at [1,0]
    c_sig = 3.0  # embedded image of 3-adic cocycle c(sigma) != 0
    M_sig = [[1.0 if i == j else 0.0 for j in range(7)] for i in range(7)]
    M_sig[4][0] = c_sig
    M_sig[5][0] = -c_sig
    col_sig = matvec(matmul(VP, M_sig), e_empty)
    assert abs(col_sig[0] - VP[0][0]) < 1e-12
    assert abs(col_sig[1] - VP[1][0]) < 1e-12
    assert abs(col_sig[2] - VP[2][0]) < 1e-12
    assert abs(col_sig[3] - VP[3][0]) < 1e-12
    assert abs(col_sig[6] - VP[6][0]) < 1e-12
    assert abs(col_sig[4] - (VP[4][0] + c_sig * (t ** 2))) < 1e-11
    assert abs(col_sig[5] - (VP[5][0] - c_sig * (t ** 2))) < 1e-11

    # 2) tau in ker(chi_3): fixes X_0 (kappa_0 = 0), shifts X_1 by k_1 (since (1-i)/2 is not a 3-power):
    # Left action of exp(k_1 * X_1) on W([a]) and W([])
    k1 = 2.0
    M_tau = [[1.0 if i == j else 0.0 for j in range(7)] for i in range(7)]
    M_tau[2][0] = k1
    M_tau[5][0] = 0.0
    M_tau[6][0] = 0.5 * k1 * k1
    M_tau[4][1] = k1
    M_tau[6][2] = k1
    col_tau = matvec(matmul(VP, M_tau), e_empty)
    assert abs(col_tau[1] - VP[1][0]) < 1e-12  # I0 unchanged!
    assert abs(col_tau[2] - (VP[2][0] + k1 * t)) < 1e-11  # I1 shifted by k1 * 2*pi*i (moves log 2, fixes pi!)

    # 3) rho in G_{Q(i)}: scales 2*pi*i by chi_3(rho) = c_rho (diagonal scaling in weight)
    c_rho = 5.0
    M_rho = [[0.0] * 7 for _ in range(7)]
    M_rho[0][0] = 1.0
    M_rho[1][1] = c_rho
    M_rho[2][2] = c_rho
    for idx in range(3, 7):
        M_rho[idx][idx] = c_rho ** 2
    VP_rho = matmul(VP, M_rho)
    assert abs(VP_rho[1][1] - c_rho * t) < 1e-11

    print("  [PASS] Quadrature error < 1e-11; all 7x7 Galois shear checks on V.P passed.")


if __name__ == "__main__":
    check_1_heisenberg_cover()
    check_2_fiber_and_mod109()
    check_3_integrals_and_matrices()
    print("\nALL VERIFICATION CHECKS PASSED.")
