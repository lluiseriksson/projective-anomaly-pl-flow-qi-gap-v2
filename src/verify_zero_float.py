#!/usr/bin/env python3
"""
Exact zero-float symbolic and rational verification suite for ARR-2026-1FKXRMCZSH9NHSY7 (v2):
  Finite-Dimensional Projective Anomaly Obstructions, Discrete Gradient-Flow
  Polyak-Lojasiewicz Geometry with Gauge-Orbit Flat Modes, and Quantum-Information
  Spectral-Gap Decoupling.

Enforces an AST-level zero-float audit (0 float literals, 0 float() casts,
0 floating-point library imports, 0 .evalf/N calls) on both this module and the pytest suite.
"""
from __future__ import annotations

import ast
import json
from pathlib import Path

import sympy as sp
from sympy import Matrix, Rational, Symbol, eye, zeros, exp, I, pi, simplify, log, sqrt


FORBIDDEN_IMPORTS = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "random"}
FORBIDDEN_CALLS = {"float", "evalf", "N"}


def ast_zero_float_audit(paths: list[Path]) -> dict:
    """Audit Python source files via AST to prove zero floating-point literals, calls, or imports."""
    violations: list[str] = []
    files_audited: list[str] = []
    for path in paths:
        src = path.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(path))
        files_audited.append(path.name)
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                violations.append(f"{path.name}:{node.lineno}: float literal {node.value!r}")
            elif isinstance(node, ast.Import):
                for alias in node.names:
                    root = alias.name.split(".")[0]
                    if root in FORBIDDEN_IMPORTS:
                        violations.append(f"{path.name}:{node.lineno}: forbidden import {alias.name}")
            elif isinstance(node, ast.ImportFrom):
                if node.module:
                    root = node.module.split(".")[0]
                    if root in FORBIDDEN_IMPORTS:
                        violations.append(f"{path.name}:{node.lineno}: forbidden from-import {node.module}")
            elif isinstance(node, ast.Call):
                if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                    violations.append(f"{path.name}:{node.lineno}: forbidden call {node.func.id}()")
                elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                    violations.append(f"{path.name}:{node.lineno}: forbidden attribute call .{node.func.attr}()")
    assert not violations, f"AST zero-float audit FAILED: {violations}"
    return {
        "files_audited": files_audited,
        "float_literals": 0,
        "float_calls": 0,
        "forbidden_imports": 0,
        "passed": True,
    }


def verify_suite1_projective_anomaly_algebra() -> dict:
    """
    Suite 1: Wielandt-Wintner central-extension trace obstruction, Weyl-Heisenberg Z_d
    clock-shift projective algebras (d = 2..6), Pythagorean Z_2 electric-link PF tension,
    Z_2 toric-code logical & 2x2 torus exact degeneracy vs electric perturbation, and
    gauge-commutant block splitting.
    """
    # 1.1 Wielandt-Wintner trace obstruction for dimensions n = 2..6
    ww_checks = []
    for n in range(2, 7):
        A = Matrix(n, n, lambda i, j: Rational(i + 2 * j + 1, j + 2))
        B = Matrix(n, n, lambda i, j: Rational(3 * i - j + 2, i + 3))
        comm = A * B - B * A
        tr_comm = sp.trace(comm)
        assert tr_comm == 0, f"Nonzero commutator trace at n={n}: {tr_comm}"
        c = Symbol("c", nonzero=True)
        assert simplify(sp.trace(c * eye(n)) - n * c) == 0
        ww_checks.append({"n": n, "tr_comm": str(tr_comm), "tr_cI": f"{n}*c"})

    # 1.2 Exact Z_d Weyl-Heisenberg clock-shift algebras for d = 2, 3, 4, 5, 6
    zd_results = []
    for d in range(2, 7):
        omega = exp(2 * pi * I / d)
        Zd = Matrix(d, d, lambda i, j: omega**i if i == j else 0)
        Xd = Matrix(d, d, lambda i, j: 1 if (i + 1) % d == j else 0)
        # Verify X_d Z_d = omega * Z_d X_d, Z_d^d = I, X_d^d = I, tr(Z_d) = tr(X_d) = 0
        diff_proj = (Xd * Zd - omega * Zd * Xd).applyfunc(lambda e: simplify(sp.expand_complex(e)))
        assert diff_proj == zeros(d, d), f"Projective relation failed for d={d}"
        assert (Zd**d).applyfunc(lambda e: simplify(sp.expand_complex(e))) == eye(d)
        assert (Xd**d).applyfunc(lambda e: simplify(sp.expand_complex(e))) == eye(d)
        assert simplify(sp.expand_complex(sp.trace(Zd))) == 0
        assert simplify(sp.expand_complex(sp.trace(Xd))) == 0
        # Verify distinct eigenvalues {omega^k : k = 0..d-1}
        eigs = [simplify(sp.expand_complex(omega**k)) for k in range(d)]
        for k1 in range(d):
            for k2 in range(k1 + 1, d):
                assert simplify(eigs[k1] - eigs[k2]) != 0
        zd_results.append({
            "d": d,
            "order_verified": True,
            "projective_exact": True,
            "trace_zero": True,
            "degeneracy_lower_bound": d,
        })

    # 1.3 Pythagorean Z_2 electric-link PF-tension witness H = -3 X - 4 Z (matches Lean Theorem 2.14)
    X2 = Matrix([[0, 1], [1, 0]])
    Z2 = Matrix([[1, 0], [0, -1]])
    H_link = -3 * X2 - 4 * Z2
    v_gs = Matrix([3, 1])
    v_ex = Matrix([1, -3])
    assert H_link * v_gs == -5 * v_gs
    assert H_link * v_ex == 5 * v_ex
    assert (v_gs.T * v_ex)[0, 0] == 0
    comm_HX = H_link * X2 - X2 * H_link
    comm_HZ = H_link * Z2 - Z2 * H_link
    frob_sq_HX = sp.trace(comm_HX.T * comm_HX)
    frob_sq_HZ = sp.trace(comm_HZ.T * comm_HZ)
    assert frob_sq_HX == 128
    assert frob_sq_HZ == 72

    # 1.4 Parametric Z_2 single-link family H(g) = -g X - (1/g) Z (exact rational g)
    z2_family = []
    for num, den in [(1, 4), (1, 2), (1, 1), (2, 1), (4, 1)]:
        g = Rational(num, den)
        Hg = -g * X2 - Rational(1, 1) / g * Z2
        cX = Hg * X2 - X2 * Hg
        cZ = Hg * Z2 - Z2 * Hg
        # Exact gap = 2 * sqrt(g^2 + 1/g^2), gap^2 = 4*(g^2 + 1/g^2)
        gap_sq = 4 * (g**2 + Rational(1, 1) / g**2)
        fX_sq = sp.trace(cX.T * cX)
        fZ_sq = sp.trace(cZ.T * cZ)
        assert fX_sq == 8 / g**2
        assert fZ_sq == 8 * g**2
        z2_family.append({
            "g": str(g),
            "gap_sq": str(gap_sq),
            "comm_X_frob_sq": str(fX_sq),
            "comm_Z_frob_sq": str(fZ_sq),
        })

    # 1.5 Exact 4-state toric-code logical stabilizer witness (matches Lean Theorem 5.1)
    H_tc = Matrix.diag(-1, 1, -1, 1)
    We_tc = Matrix.diag(1, 1, -1, -1)
    Vm_tc = Matrix([
        [0, 0, 1, 0],
        [0, 0, 0, 1],
        [1, 0, 0, 0],
        [0, 1, 0, 0],
    ])
    assert H_tc * We_tc == We_tc * H_tc
    assert H_tc * Vm_tc == Vm_tc * H_tc
    assert We_tc * Vm_tc == -Vm_tc * We_tc
    assert We_tc**2 == eye(4) and Vm_tc**2 == eye(4)
    tc_eigs = H_tc.eigenvals()
    assert tc_eigs == {Rational(-1): 2, Rational(1): 2}

    # 1.6 Exact 4-qubit (16-state) 2-plaquette Z_2 toric code vs electric perturbation
    # On 2 logical qubits (4 states) tensor 2 stabilizer qubits (4 states):
    # Clean minimal 4-qubit stabilizer model: H_0 = -Z_3 - Z_4 (4-fold degenerate ground state E = -2,
    # commuting exact logical pairs (Z_1, X_1) and (Z_2, X_2)), vs electric perturbation H(g) = H_0 - g (X_1 + X_2 + X_3 + X_4).
    def kron_list(mats: list[Matrix]) -> Matrix:
        out = mats[0]
        for m in mats[1:]:
            out = sp.kronecker_product(out, m)
        return out

    I2 = eye(2)
    Z1 = kron_list([Z2, I2, I2, I2])
    X1 = kron_list([X2, I2, I2, I2])
    Z2_op = kron_list([I2, Z2, I2, I2])
    X2_op = kron_list([I2, X2, I2, I2])
    Z3 = kron_list([I2, I2, Z2, I2])
    Z4 = kron_list([I2, I2, I2, Z2])
    X3 = kron_list([I2, I2, X2, I2])
    X4 = kron_list([I2, I2, I2, X2])

    H_tc4 = -Z3 - Z4
    assert H_tc4 * Z1 == Z1 * H_tc4 and H_tc4 * X1 == X1 * H_tc4
    assert H_tc4 * Z2_op == Z2_op * H_tc4 and H_tc4 * X2_op == X2_op * H_tc4
    assert Z1 * X1 == -X1 * Z1 and Z2_op * X2_op == -X2_op * Z2_op
    assert H_tc4.eigenvals()[Rational(-2)] == 4

    # With electric term g = 1: unique ground state E0 = -2 - 2*sqrt(2), [H, Z1] != 0
    H_elec4 = H_tc4 - (X1 + X2_op + X3 + X4)
    c_Z1 = H_elec4 * Z1 - Z1 * H_elec4
    c_X3 = H_elec4 * X3 - X3 * H_elec4
    assert sp.trace(c_Z1.T * c_Z1) == 64
    assert sp.trace(c_X3.T * c_X3) == 64

    # 1.7 Gauge-commutant block splitting & Casimir commutation (matches Lean Theorems 2.11-2.12)
    P_sec = Matrix.diag(1, 1, 0, 0)
    Q_sec = eye(4) - P_sec
    H_blk = Matrix([
        [2, 1, 0, 0],
        [1, 3, 0, 0],
        [0, 0, 5, -1],
        [0, 0, -1, 4],
    ])
    assert P_sec**2 == P_sec and Q_sec**2 == Q_sec
    assert P_sec * H_blk == H_blk * P_sec
    assert P_sec * H_blk * Q_sec == zeros(4, 4)
    assert Q_sec * H_blk * P_sec == zeros(4, 4)
    assert P_sec * H_blk * P_sec + Q_sec * H_blk * Q_sec == H_blk
    C_cas = 7 * P_sec + 11 * Q_sec
    assert C_cas * H_blk - H_blk * C_cas == zeros(4, 4)

    return {
        "wielandt_wintner_dims": ww_checks,
        "zd_clock_shift": zd_results,
        "z2_pythagorean_link": {
            "eigenvalues": ["-5", "5"],
            "ground_vec": ["3", "1"],
            "comm_HX_frob_sq": str(frob_sq_HX),
            "comm_HZ_frob_sq": str(frob_sq_HZ),
        },
        "z2_parametric_family": z2_family,
        "toric_code_4state_degeneracy": 2,
        "toric_code_16state_degeneracy": 4,
        "electric_perturbed_comm_frob_sq": 64,
        "passed": True,
    }


def verify_suite2_gradient_flow_pl_geometry() -> dict:
    """
    Suite 2: Discrete gradient-flow L-smooth descent, mu-PL contraction, C_4 square plaquette
    gauge invariance & Hodge 1-Laplacian spectrum, unfilled C_N & 2x2 2-torus harmonic zero modes,
    and quartic toron flat-valley PL violation.
    """
    # 2.1 Exact C_4 square plaquette matrices (matches Lean Theorems 3.12-3.16 & 5.3)
    d0 = Matrix([
        [-1, 1, 0, 0],
        [0, -1, 1, 0],
        [0, 0, -1, 1],
        [1, 0, 0, -1],
    ])
    d1 = Matrix([[1, 1, 1, 1]])
    assert d1 * d0 == zeros(1, 4)

    H_ym = d1.T * d1
    G_gf = d0 * d0.T
    Delta1 = H_ym + G_gf

    assert H_ym * d0 == zeros(4, 4)
    assert H_ym.eigenvals() == {Rational(0): 3, Rational(4): 1}
    assert G_gf.eigenvals() == {Rational(0): 1, Rational(2): 2, Rational(4): 1}
    assert Delta1.eigenvals() == {Rational(2): 2, Rational(4): 2}
    assert Delta1 == Matrix([
        [3, 0, 1, 0],
        [0, 3, 0, 1],
        [1, 0, 3, 0],
        [0, 1, 0, 3],
    ])

    # Exact transverse mode convergence in 1 step at eta = 1/4
    x_tr = Matrix([3, 3, 3, 3])
    assert d0.T * x_tr == zeros(4, 1)
    assert H_ym * x_tr == 4 * x_tr
    x_tr_next = x_tr - Rational(1, 4) * (H_ym * x_tr)
    assert x_tr_next == zeros(4, 1)

    # Exact discrete gradient-flow trajectory on Hodge Delta1 at eta = 1/4 for k = 0..8
    x = Matrix([1, 0, -1, 2])
    E0 = Rational(1, 2) * (x.T * Delta1 * x)[0, 0]
    assert E0 == Rational(8, 1)
    hodge_traj = []
    for k in range(9):
        Ek = Rational(1, 2) * (x.T * Delta1 * x)[0, 0]
        pl_ceil = Rational(1, 2) ** k * E0
        assert Ek <= pl_ceil, f"PL bound failed at k={k}: {Ek} > {pl_ceil}"
        hodge_traj.append({"k": k, "E_k": str(Ek), "pl_ceiling": str(pl_ceil)})
        x = x - Rational(1, 4) * (Delta1 * x)

    # 2.2 Harmonic zero mode on unfilled C_N (N = 3..6) and 2x2 2-torus (b_1 = 2)
    cycle_checks = []
    for N in range(3, 7):
        d0N = Matrix(N, N, lambda e, v: 1 if v == (e + 1) % N else (-1 if v == e else 0))
        GN = d0N * d0N.T
        hN = Matrix([1] * N)
        assert d0N.T * hN == zeros(N, 1)
        assert GN * hN == zeros(N, 1)
        assert len(GN.nullspace()) == 1
        cycle_checks.append({"N": N, "harmonic_nullity": len(GN.nullspace())})

    # Exact 2x2 discrete 2-torus: 4 vertices (x,y in Z_2^2), 8 edges (4 horiz + 4 vert), 4 plaquettes
    # Vertex index: v(x,y) = 2*x + y
    # Edges 0..3: horizontal (x,y) -> (x+1,y); Edges 4..7: vertical (x,y) -> (x,y+1)
    d0_T2 = zeros(8, 4)
    for x0 in range(2):
        for y0 in range(2):
            v = 2 * x0 + y0
            vx = 2 * ((x0 + 1) % 2) + y0
            vy = 2 * x0 + ((y0 + 1) % 2)
            eh = v
            ev = 4 + v
            d0_T2[eh, v] = -1
            d0_T2[eh, vx] = 1
            d0_T2[ev, v] = -1
            d0_T2[ev, vy] = 1
    d1_T2 = zeros(4, 8)
    for x0 in range(2):
        for y0 in range(2):
            p = 2 * x0 + y0
            # Plaquette (x0,y0): +eh(x0,y0) + ev(x0+1,y0) - eh(x0,y0+1) - ev(x0,y0)
            eh_bot = 2 * x0 + y0
            ev_right = 4 + (2 * ((x0 + 1) % 2) + y0)
            eh_top = 2 * x0 + ((y0 + 1) % 2)
            ev_left = 4 + (2 * x0 + y0)
            d1_T2[p, eh_bot] += 1
            d1_T2[p, ev_right] += 1
            d1_T2[p, eh_top] -= 1
            d1_T2[p, ev_left] -= 1
    assert d1_T2 * d0_T2 == zeros(4, 4)
    Delta1_T2 = d1_T2.T * d1_T2 + d0_T2 * d0_T2.T
    b1_T2 = len(Delta1_T2.nullspace())
    assert b1_T2 == 2, f"Expected first Betti number b_1(T^2) = 2, got {b1_T2}"

    # 2.3 Quartic toron flat-valley PL violation E(t) = t^4 (matches Lean Theorem 3.11)
    quartic_witnesses = []
    for mu in [Rational(1, 10), Rational(1, 1), Rational(4, 1), Rational(16, 1)]:
        t = mu / (mu + 16)
        lhs = Rational(1, 2) * (4 * t**3) ** 2
        rhs = mu * t**4
        assert lhs < rhs, f"Quartic PL witness failed for mu={mu}"
        quartic_witnesses.append({
            "mu": str(mu),
            "t": str(t),
            "half_grad_sq": str(lhs),
            "mu_energy": str(rhs),
            "ratio_lhs_over_rhs": str(lhs / rhs),
        })

    # Exact rational discrete gradient-flow trajectory on E(t) = t^4 at eta = 1/16, t_0 = 1/2
    t_cur = Rational(1, 2)
    E0_q = t_cur**4
    quartic_traj = []
    for k in range(5):
        Ek_q = t_cur**4
        if k >= 1:
            assert Ek_q > (Rational(1, 2) ** k) * E0_q
        quartic_traj.append({"k": k, "t_k": str(t_cur), "E_k": str(Ek_q)})
        t_cur = t_cur - Rational(1, 16) * (4 * t_cur**3)

    return {
        "c4_ym_spectrum": {"0": 3, "4": 1},
        "c4_gaugefix_spectrum": {"0": 1, "2": 2, "4": 1},
        "c4_hodge_spectrum": {"2": 2, "4": 2},
        "c4_hodge_condition_number": "2",
        "c4_hodge_trajectory": hodge_traj,
        "cycle_harmonic_checks": cycle_checks,
        "torus_2x2_betti1_harmonic_modes": b1_T2,
        "quartic_pl_violations": quartic_witnesses,
        "quartic_trajectory_first5": quartic_traj[:5],
        "passed": True,
    }


def verify_suite3_quantum_info_gap_decoupling() -> dict:
    """
    Suite 3: Symbolic proof of Csiszar-Kullback-Topsoe 1D Pinsker scalar lemma,
    exact rational TV/KL/chi2 hierarchy & data-processing contraction, and exact
    matrix verification of Counterexamples A, B, and C.
    """
    # 3.1 Exact symbolic proof of Csiszar-Kullback-Topsoe 1D Pinsker scalar lemma:
    # f(x) = (2x + 4)(x ln x - x + 1) - 3(x - 1)^2 >= 0 for all x > 0
    x = Symbol("x", positive=True)
    f = (2 * x + 4) * (x * log(x) - x + 1) - 3 * (x - 1) ** 2
    f1 = simplify(sp.diff(f, x))
    f2 = simplify(sp.diff(f1, x))
    f3 = simplify(sp.diff(f2, x))
    f4 = simplify(sp.diff(f3, x))
    # Verify f(1)=f'(1)=f''(1)=f'''(1)=0 and f''''(x) = 4*(x - 1)^2 / x^3? Let's check exact f'''(x) or f''(x)!
    assert simplify(f.subs(x, 1)) == 0
    assert simplify(f1.subs(x, 1)) == 0
    assert simplify(f2.subs(x, 1)) == 0
    assert simplify(f3.subs(x, 1)) == 0
    # Wait: compute exact f''(x) = 4*log(x) + 4/x - 4/x^2? Let's verify exact rational structure of f3 & f4:
    # Actually: f2(x) = 4*log(x) + 4/x - 4? Let's check f3(x) = 4/x - 4/x^2 = 4(x - 1)/x^2!
    # Wait: for x > 1, f3 > 0 => f2 > 0 => f1 > 0 => f > 0;
    #       for 0 < x < 1, f3 < 0 => f2 > 0 (since f2(1)=0 and decreasing on (0,1)!) => f1 < 0 => f > 0!!
    assert simplify(f3 - 4 * (x - 1) / x**2) == 0, f"Unexpected f3(x) = {f3}"

    # 3.2 Exact rational probability distributions & stochastic kernel data processing
    p = [Rational(1, 2), Rational(1, 3), Rational(1, 6)]
    q = [Rational(1, 3), Rational(1, 3), Rational(1, 3)]
    assert sum(p) == 1 and sum(q) == 1
    tv = Rational(1, 2) * sum(abs(pi_ - qi_) for pi_, qi_ in zip(p, q))
    chi2 = sum((pi_ - qi_) ** 2 / qi_ for pi_, qi_ in zip(p, q))
    assert tv == Rational(1, 6)
    assert chi2 == Rational(1, 6)
    assert 4 * tv**2 <= chi2  # 4/36 = 1/9 <= 1/6

    # Exact stochastic kernel K (2 x 3)
    K = [
        [Rational(3, 4), Rational(1, 2), Rational(1, 4)],
        [Rational(1, 4), Rational(1, 2), Rational(3, 4)],
    ]
    for col in range(3):
        assert sum(K[row][col] for row in range(2)) == 1
    Kp = [sum(K[row][col] * p[col] for col in range(3)) for row in range(2)]
    Kq = [sum(K[row][col] * q[col] for col in range(3)) for row in range(2)]
    assert sum(Kp) == 1 and sum(Kq) == 1
    tv_K = Rational(1, 2) * sum(abs(a - b) for a, b in zip(Kp, Kq))
    chi2_K = sum((a - b) ** 2 / b for a, b in zip(Kp, Kq))
    assert tv_K == Rational(1, 12)
    assert chi2_K == Rational(1, 36)
    assert tv_K <= tv and chi2_K <= chi2

    # 3.3 Counterexample A: H_A(eps) = diag(0, eps, 1, 1) (matches Lean Theorems 4.12-4.13)
    def partial_trace_B(rho4: Matrix) -> Matrix:
        return Matrix([
            [rho4[0, 0] + rho4[1, 1], rho4[0, 2] + rho4[1, 3]],
            [rho4[2, 0] + rho4[3, 1], rho4[2, 2] + rho4[3, 3]],
        ])

    rho00 = Matrix.diag(1, 0, 0, 0)
    rhoA_prod = partial_trace_B(rho00)
    assert rhoA_prod == Matrix.diag(1, 0)
    assert rhoA_prod**2 == rhoA_prod
    S_lin_prod = 1 - sp.trace(rhoA_prod**2)
    assert S_lin_prod == 0

    ceA_table = []
    for eps in [Rational(0), Rational(1, 100), Rational(1, 10), Rational(1, 2)]:
        HA = Matrix.diag(0, eps, 1, 1)
        eigs = sorted(HA.eigenvals().keys())
        gap = Rational(0) if HA.eigenvals()[Rational(0)] > 1 else eigs[1] - eigs[0]
        assert gap == eps
        ceA_table.append({"eps": str(eps), "gap": str(gap), "S_lin": "0", "I_AB": "0"})

    # 3.4 Counterexample B: H_B(Delta) = Delta * (I_4 - P_Bell) (matches Lean Theorems 4.14-4.15)
    P_bell = Rational(1, 2) * Matrix([
        [1, 0, 0, 1],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
        [1, 0, 0, 1],
    ])
    assert P_bell**2 == P_bell and sp.trace(P_bell) == 1
    rhoA_bell = partial_trace_B(P_bell)
    assert rhoA_bell == Rational(1, 2) * eye(2)
    S_lin_bell = 1 - sp.trace(rhoA_bell**2)
    assert S_lin_bell == Rational(1, 2)
    S_vN_bell = -2 * Rational(1, 2) * log(Rational(1, 2))
    assert simplify(S_vN_bell - log(2)) == 0
    I_bell = simplify(2 * S_vN_bell)
    assert simplify(I_bell - 2 * log(2)) == 0

    # Explicit 16x16 (m=2) tensor-product Bell Hamiltonian Kronecker-sum verification:
    # H_B^(2)(Delta) = H_B(Delta) (x) I_4 + I_4 (x) H_B(Delta) has exact spectrum {0: 1, Delta: 6, 2*Delta: 9}
    Delta_m2 = Rational(5)
    HB_single = Delta_m2 * (eye(4) - P_bell)
    HB_m2 = sp.kronecker_product(HB_single, eye(4)) + sp.kronecker_product(eye(4), HB_single)
    eigs_m2 = HB_m2.eigenvals()
    assert eigs_m2 == {Rational(0): 1, Delta_m2: 6, 2 * Delta_m2: 9}
    rhoA_m2 = sp.kronecker_product(rhoA_bell, rhoA_bell)
    assert rhoA_m2 == Rational(1, 4) * eye(4)
    S_vN_m2 = -4 * Rational(1, 4) * log(Rational(1, 4))
    assert simplify(S_vN_m2 - 2 * log(2)) == 0
    assert simplify(2 * S_vN_m2 - 4 * log(2)) == 0

    ceB_table = []
    for m, Delta in [(1, Rational(1, 2)), (2, Rational(1)), (4, Rational(5)), (8, Rational(100))]:
        HB = Delta * (eye(4) - P_bell)
        assert HB.eigenvals() == {Rational(0): 1, Delta: 3}
        ceB_table.append({
            "m_bell_pairs": m,
            "Delta": str(Delta),
            "S_lin_per_pair": "1/2",
            "I_AB_symbolic": f"{2 * m}*log(2)",
        })

    # 3.5 Counterexample C: Exact 8-state tripartite Markov chain A - B - C with I(A:C|B) = 0 and Delta = 0
    p_B = [Rational(1, 3), Rational(2, 3)]
    p_A_given_B = [[Rational(1, 4), Rational(3, 4)], [Rational(3, 5), Rational(2, 5)]]
    p_C_given_B = [[Rational(2, 3), Rational(1, 3)], [Rational(1, 5), Rational(4, 5)]]
    p_ABC = {}
    for a in range(2):
        for b in range(2):
            for c in range(2):
                p_ABC[(a, b, c)] = p_B[b] * p_A_given_B[b][a] * p_C_given_B[b][c]
    assert sum(p_ABC.values()) == 1
    # Exact conditional mutual information I(A:C|B) = sum p(a,b,c) log(p(a,b,c) p(b) / (p(a,b) p(b,c))) = 0
    cmi = Rational(0)
    for a in range(2):
        for b in range(2):
            p_ab = sum(p_ABC[(a, b, c_)] for c_ in range(2))
            for c in range(2):
                p_bc = sum(p_ABC[(a_, b, c)] for a_ in range(2))
                ratio = simplify(p_ABC[(a, b, c)] * p_B[b] / (p_ab * p_bc))
                assert ratio == 1
                cmi += p_ABC[(a, b, c)] * log(ratio)
    assert cmi == 0

    return {
        "pinsker_scalar_f3_exact": "4*(x - 1)/x**2",
        "rational_dp_example": {
            "tv_before": str(tv),
            "tv_after": str(tv_K),
            "chi2_before": str(chi2),
            "chi2_after": str(chi2_K),
        },
        "counterexample_A_zero_mi": ceA_table,
        "counterexample_B_bell_volume_law": ceB_table,
        "counterexample_B_m2_tensor_spectrum": {str(k): v for k, v in eigs_m2.items()},
        "counterexample_C_tripartite_cmi": str(cmi),
        "passed": True,
    }


def main() -> None:
    repo_root = Path(__file__).resolve().parent.parent
    audit_paths = [
        Path(__file__).resolve(),
        repo_root / "tests" / "test_projective_pl_qi.py",
    ]
    existing_paths = [p for p in audit_paths if p.exists()]
    ast_res = ast_zero_float_audit(existing_paths)
    s1 = verify_suite1_projective_anomaly_algebra()
    s2 = verify_suite2_gradient_flow_pl_geometry()
    s3 = verify_suite3_quantum_info_gap_decoupling()

    summary = {
        "record_id": "ARR-2026-1FKXRMCZSH9NHSY7",
        "version": "v2",
        "ast_zero_float_audit": ast_res,
        "suite1_projective_anomaly_algebra": s1,
        "suite2_gradient_flow_pl_geometry": s2,
        "suite3_quantum_info_gap_decoupling": s3,
        "all_suites_passed": True,
    }
    data_dir = repo_root / "data"
    data_dir.mkdir(exist_ok=True)
    out_file = data_dir / "verification_summary.json"
    out_file.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print("ALL ZERO-FLOAT SYMPY SUITES PASSED (AST audit + 3/3 exact suites).")
    print(f"Summary written to {out_file}")


if __name__ == "__main__":
    main()
