# Finite-Dimensional Projective Anomaly Obstructions, Discrete Gradient-Flow Polyak–Łojasiewicz Geometry with Gauge-Orbit Flat Modes, and Quantum-Information Spectral-Gap Decoupling

**Record ID:** `ARR-2026-1FKXRMCZSH9NHSY7` (Version 2)  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Date:** 2026-12-12  
**Canonical Source of Truth:** `paper.pdf`  
**Public MIT Artifact Repository:** https://github.com/lluiseriksson/projective-anomaly-pl-flow-qi-gap-v2 (tag `v1.0.0`)

## Summary

Version 2 of Record `ARR-2026-1FKXRMCZSH9NHSY7` explicitly retracts all unproved four-dimensional continuum Yang–Mills existence, Osterwalder–Schrader reconstruction, all-coupling mass-gap, and unconditional gradient-flow spectral reduction claims from Version 1, replacing them with a self-contained, formally verified finite-dimensional theory across three rigorously separated pillars:

1. **Pillar 1 (Projective Anomaly Algebra & Perron–Frobenius Tension):** Wielandt–Wintner finite-dimensional central-extension trace obstruction, projective pair incompatibility with 1D eigenspaces, exact finite-volume Perron–Frobenius tension theorem, exact $d$-fold Weyl–Heisenberg degeneracy via general eigenvector linear independence, exact rational ($\mathbb{Z}_2$ Pauli, Pythagorean electric link $H=-3X-4Z$, $4$-state toric code) and cyclotomic ($\mathbb{Q}[\omega_3]$, $\mathbb{Z}_3$ clock-shift) witnesses, and orthogonal gauge-commutant block splitting.
2. **Pillar 2 (Discrete Gradient-Flow PL Geometry & Gauge-Orbit / Harmonic Obstructions):** Exact $L$-smooth descent lemma, $\mu \le L$ consistency bound, geometric PL convergence $(1-\mu/L)^k$, arbitrary-dimension spectral-gap-to-PL theorem, kernel flat-mode obstruction, quartic toron flat-valley PL violation ($E(t)=t^4$), and the exact $C_4$ square plaquette dichotomy ($H_{\mathrm{YM}}$ spectrum $\{0^3,4\}$, transverse $\mu_\perp=4$, filled Hodge $\Delta_1$ sandwich $2\|x\|^2 \le \langle x,\Delta_1 x\rangle \le 4\|x\|^2$ with rate $(1/2)^k$, vs.\ unfilled-cycle / $2\times 2$ torus harmonic zero modes $b_1=1,2$).
3. **Pillar 3 (Finite-Space Information Divergences & Two-Sided MI-vs-Gap Decoupling):** Square-root-free weighted Cauchy–Schwarz, exact TV/$\chi^2$/KL data-processing inequalities, complete Pinsker hierarchy $2\operatorname{TV}^2 \le D_{\mathrm{KL}} \le \chi^2$, and exact two-sided finite-dimensional Hamiltonian counterexamples (Family A: $I=0$, $\Delta=\varepsilon\ge 0$; Family B: arbitrary $\Delta>0$, $\rho_A=\frac{1}{2}I_2$, volume-law $I_m=2m\ln 2$; Family C: exact tripartite Markov $I(A:C|B)=0$ at $\Delta=0$).

All **67** headline theorems are verified in standalone zero-Mathlib Lean 4.36.0 (`-DwarningAsError=true`, 0 `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only), paired with an AST-audited zero-float SymPy/pytest suite (3/3 suites, 5/5 `pytest -W error`).
