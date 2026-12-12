# Finite-Dimensional Projective Anomaly Obstructions, Discrete Gradient-Flow Polyak–Łojasiewicz Geometry with Gauge-Orbit Flat Modes, and Quantum-Information Spectral-Gap Decoupling

**AIRR.SCIENCE Record:** `ARR-2026-1FKXRMCZSH9NHSY7` (Version 2)  
**Canonical URL:** https://airr.science/papers/ARR-2026-1FKXRMCZSH9NHSY7/  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**License:** Code & Lean formalization: MIT | Manuscript: CC-BY-4.0 | Data & Metadata: CC0-1.0

## Overview

This repository contains the complete, self-contained formal verification and exact symbolic/rational verification suite for **Version 2** of Record `ARR-2026-1FKXRMCZSH9NHSY7`. Version 2 explicitly retracts every unproved four-dimensional continuum Yang–Mills existence, Osterwalder–Schrader reconstruction, and all-coupling mass-gap claim from Version 1, replacing them with three formally verified finite-dimensional pillars and exact two-sided obstruction theorems:

1. **Pillar 1 — Projective Anomaly Algebra & Perron–Frobenius Tension (`lean/ProjectiveAnomalyAlgebra.lean`):**
   - Wielandt–Wintner finite-dimensional central-extension trace obstruction (`[A, B] ≠ c I_n` for `n ≥ 1, c ≠ 0`).
   - Projective pair `U V = ω V U` (`ω ≠ 1`) incompatibility with 1D eigenspaces and exact Perron–Frobenius tension theorem.
   - Exact $d$-fold Weyl–Heisenberg spectral degeneracy via general linear independence of eigenvectors with distinct eigenvalues.
   - Concrete exact realizations over $\mathbb{Q}$ ($\mathbb{Z}_2$ Pauli algebra, Pythagorean link $H = -3X - 4Z$, 4-state toric-code logical stabilizer) and the exact Eisenstein cyclotomic field $\mathbb{Q}[\omega_3]$ ($\mathbb{Z}_3$ clock-shift algebra).
   - Orthogonal gauge-commutant block splitting and sector Casimir commutation.

2. **Pillar 2 — Discrete Gradient-Flow PL Geometry & Gauge-Orbit / Harmonic Flat Modes (`lean/GradientFlowPLGeometry.lean`):**
   - Exact $L$-smooth descent lemma, condition-number consistency bound `μ ≤ L`, geometric $\mu$-PL contraction `(1 - μ/L)^k`, and arbitrary-dimension spectral-gap-to-PL theorem via Cauchy–Schwarz.
   - Kernel flat-mode obstruction (`A g = 0 ⇒ μ = 0`) and quartic toron flat-valley PL violation (`E(t) = t^4` has no global `μ > 0`).
   - Exact $C_4$ square plaquette dichotomy over $\mathbb{Q}$: gauge invariance `H_YM d_0 = 0`, un-gauge-fixed zero gap (`{0^3, 4}`), transverse Coulomb recovery (`μ_⊥ = 4`), filled-plaquette Hodge 1-Laplacian sandwich `2‖x‖² ≤ ⟨x, Δ_1 x⟩ ≤ 4‖x‖²` (`κ = 2`, rate `(1/2)^k`), and unfilled-cycle / $2\times 2$ torus harmonic flat-mode survival ($b_1 = 1, 2$).

3. **Pillar 3 — Finite-Space Information Divergences & Two-Sided MI-vs-Gap Decoupling (`lean/QuantumInfoGapDecoupling.lean`):**
   - Square-root-free weighted Cauchy–Schwarz, exact data-processing inequalities for Total Variation, Pearson $\chi^2$-divergence, and relative entropy $D_{\mathrm{KL}}$ (over the abstract `OrderedLogOps F` interface, with the concrete 1D CKT scalar bound certified in SymPy), and the complete hierarchy `2 TV² ≤ D_KL ≤ χ²`.
   - Exact two-sided Hamiltonian counterexamples proving complete logical independence between mutual information / tripartite Markov chains (`I(A:C|B) = 0`) and spectral mass gap `Δ`. In Lean, `volume_law_mi_uniform_gap_scaling` and `tripartite_markov_zero_cmi_exact` mechanize the simplified algebraic sum and already-factored zero-KL identities (Petz recovery fidelity `F = 1` is not formalized in Lean), while the explicit $16\times 16$ (`m = 2`) tensor-product Bell Hamiltonian gap, $8$-state tripartite Markov marginalization, $16$-state toric-code electric perturbation, and $2\times 2$ torus Betti number $b_1(T^2) = 2$ are certified in `src/verify_zero_float.py`.

## Reproducing All Checks

```bash
# 1. Standalone zero-Mathlib Lean 4.36.0 build (-DwarningAsError=true) and 67-theorem axiom audit
lake build
lake env lean lean/AuditAxioms.lean

# 2. AST zero-float audit + 3/3 exact rational/symbolic SymPy suites + pytest -W error
python3 src/verify_zero_float.py
pytest -v -W error tests/
```
