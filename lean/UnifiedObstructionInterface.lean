/-
  UnifiedObstructionInterface.lean
  Module 5: Synthesis & Retraction-Ledger Boundary Theorems uniting Pillars 1, 2, and 3:
  - Concrete 4-state Z_2 toric-code logical degeneracy witness (complementing Theorem 2.14)
  - Hodge-Laplacian plaquette geometric PL contraction rate `(1/2)^k`
  - Two-sided MI-vs-spectral-gap logical independence theorem
  - Complete information-divergence hierarchy `2 TV² ≤ D_KL ≤ χ²`
  - Unified conditional interface & v1 retraction-obstruction synthesis.
-/
import LinearAlgebraBase
import ProjectiveAnomalyAlgebra
import GradientFlowPLGeometry
import QuantumInfoGapDecoupling

namespace ProjectiveAnomalyPLQI

section ToricCodeLogicalWitness

/-- Minimal 2-qubit (4-state) Z_2 toric-code logical stabilizer Hamiltonian
    `H_TC = -I_2 ⊗ Z_2 = diag(-1, 1, -1, 1)` over `Q`:
    ground energy `E₀ = -1` has 2-fold logical degeneracy (`span{e₀, e₂}`),
    and excited energy `E₁ = +1` (exact gap `Δ = 2`). -/
def toricLogicalHam : Mat 4 Q := fun i j =>
  match i.val, j.val with
  | 0, 0 | 2, 2 => Q.ofInt (-1)
  | 1, 1 | 3, 3 => Q.ofInt 1
  | _, _ => Q.ofInt 0

/-- Logical electric string operator `W_e = Z_1 ⊗ I_2 = diag(1, 1, -1, -1)`. -/
def toricLogicalWe : Mat 4 Q := fun i j =>
  match i.val, j.val with
  | 0, 0 | 1, 1 => Q.ofInt 1
  | 2, 2 | 3, 3 => Q.ofInt (-1)
  | _, _ => Q.ofInt 0

/-- Logical magnetic string operator `V_m = X_1 ⊗ I_2` swapping qubit-1 basis `0 ↔ 2`, `1 ↔ 3`. -/
def toricLogicalVm : Mat 4 Q := fun i j =>
  match i.val, j.val with
  | 0, 2 | 2, 0 | 1, 3 | 3, 1 => Q.ofInt 1
  | _, _ => Q.ofInt 0

/-- Theorem 5.1 (Exact Toric-Code Logical Projective Algebra & 2-Fold Ground Degeneracy):
    `H_TC` commutes identically with BOTH `W_e` and `V_m`, `W_e V_m = -V_m W_e`,
    `W_e² = V_m² = I₄`, and `H_TC` has NO 1-dimensional ground eigenspace at `E₀ = -1`
    (concrete realization of Theorem 2.5 opposite to Theorem 2.14). -/
theorem pillar1_z2_toric_code_logical_degeneracy :
    matMul toricLogicalHam toricLogicalWe = matMul toricLogicalWe toricLogicalHam ∧
    matMul toricLogicalHam toricLogicalVm = matMul toricLogicalVm toricLogicalHam ∧
    matMul toricLogicalWe toricLogicalVm = matSmul (Q.ofInt (-1)) (matMul toricLogicalVm toricLogicalWe) ∧
    matMul toricLogicalWe toricLogicalWe = matId 4 ∧
    matMul toricLogicalVm toricLogicalVm = matId 4 ∧
    ¬ IsOneDimEigenspace toricLogicalHam (Q.ofInt (-1)) := by
  have hHW : matMul toricLogicalHam toricLogicalWe = matMul toricLogicalWe toricLogicalHam := by
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
      apply Quotient.sound; change qEquiv _ _; rfl
  have hHV : matMul toricLogicalHam toricLogicalVm = matMul toricLogicalVm toricLogicalHam := by
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
      apply Quotient.sound; change qEquiv _ _; rfl
  have hProj : matMul toricLogicalWe toricLogicalVm = matSmul (Q.ofInt (-1)) (matMul toricLogicalVm toricLogicalWe) := by
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
      apply Quotient.sound; change qEquiv _ _; rfl
  have hW2 : matMul toricLogicalWe toricLogicalWe = matId 4 := by
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
      simp only [matId, Fin.mk.injEq]; apply Quotient.sound; change qEquiv _ _; rfl
  have hV2 : matMul toricLogicalVm toricLogicalVm = matId 4 := by
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
      simp only [matId, Fin.mk.injEq]; apply Quotient.sound; change qEquiv _ _; rfl
  have hm1_ne1 : Q.ofInt (-1) ≠ CommRingOps.one := by
    intro h
    have hq : qEquiv _ _ := Quotient.exact h
    unfold qEquiv at hq; simp at hq
  refine ⟨hHW, hHV, hProj, hW2, hV2, ?_⟩
  intro h1D
  exact projective_commuting_ham_forces_degeneracy toricLogicalHam toricLogicalWe toricLogicalVm
    (Q.ofInt (-1)) (Q.ofInt (-1)) hm1_ne1 ⟨toricLogicalWe, hW2, hW2⟩ ⟨toricLogicalVm, hV2, hV2⟩
    hHW hHV hProj h1D

/-- Theorem 5.2 (Pillar 1 Unified Finite-Volume Anomaly vs. Perron-Frobenius Dichotomy):
    For any finite-dimensional Hamiltonian `H` and invertible projective pair `U V = ω V U` (`ω ≠ 1`),
    either exact symmetry fails (`[H, U] ≠ 0 ∨ [H, V] ≠ 0`) OR no eigenspace of `H` is 1-dimensional. -/
theorem pillar1_anomaly_pf_dichotomy {K : Type} [FieldOps K] {n : Nat}
    (H U V : Mat n K) (omega E : K)
    (hOm : omega ≠ CommRingOps.one)
    (hUinv : IsInvertibleMat U) (hVinv : IsInvertibleMat V)
    (hProj : matMul U V = matSmul omega (matMul V U)) :
    (matComm H U ≠ matZero n ∨ matComm H V ≠ matZero n) ∨ ¬ IsOneDimEigenspace H E := by
  by_cases h1D : IsOneDimEigenspace H E
  · exact Or.inl (perron_frobenius_projective_tension H U V omega E hOm hUinv hVinv hProj h1D)
  · exact Or.inr h1D

end ToricCodeLogicalWitness

section Pillar2Synthesis

/-- Theorem 5.3 (Exact `(1/2)^k` Geometric Convergence of Discrete Gradient Flow on the
    Hodge-Gauge-Fixed Plaquette `Δ₁ = d₁ᵀ d₁ + d₀ d₀ᵀ`):
    With step size `η = 1/4`, `E_{Δ₁}(x_k) ≤ (1/2)^k E_{Δ₁}(x₀)` for every `x₀ : Vec 4 Q` and `k : Nat`. -/
theorem pillar2_plaquette_hodge_pl_geometric_convergence (x₀ : Vec 4 Q) (k : Nat) :
    OrderedFieldOps.le
      (quadEnergy plaquetteHodge (gdIter (quadGrad plaquetteHodge) (FieldOps.inv (Q.ofInt 4)) x₀ k))
      (CommRingOps.mul (rPow (Q.mk 1 2) k) (quadEnergy plaquetteHodge x₀)) := by
  have hSym : IsSymMat plaquetteHodge := by
    intro i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
      apply Quotient.sound; change qEquiv _ _; rfl
  have h4pos : fLt (CommRingOps.zero : Q) (Q.ofInt 4) := by
    refine ⟨by change Q.leRaw _ _; unfold Q.leRaw; simp, ?_⟩
    intro h; have hq : qEquiv _ _ := Quotient.exact h; unfold qEquiv at hq; simp at hq
  have h2pos : fLt (CommRingOps.zero : Q) (Q.ofInt 2) := by
    refine ⟨by change Q.leRaw _ _; unfold Q.leRaw; simp, ?_⟩
    intro h; have hq : qEquiv _ _ := Quotient.exact h; unfold qEquiv at hq; simp at hq
  have hrate_eq : rSub (CommRingOps.one : Q) (CommRingOps.mul (FieldOps.inv (Q.ofInt 4)) (Q.ofInt 2)) = Q.mk 1 2 := by
    apply Quotient.sound; change qEquiv _ _; rfl
  have hrate_nn : OrderedFieldOps.le (CommRingOps.zero : Q)
      (rSub CommRingOps.one (CommRingOps.mul (FieldOps.inv (Q.ofInt 4)) (Q.ofInt 2))) := by
    rw [hrate_eq]; change Q.leRaw _ _; unfold Q.leRaw; simp
  have hSmAll : ∀ x : Vec 4 Q, IsLSmoothAt (quadEnergy plaquetteHodge) (quadGrad plaquetteHodge) (Q.ofInt 4) x :=
    fun x => quadratic_is_L_smooth plaquetteHodge (Q.ofInt 4) hSym
      (fun h => (plaquette_hodge_laplacian_spectral_bounds h).2) x
  have hPLAll : ∀ x : Vec 4 Q, IsPLAt (quadEnergy plaquetteHodge) (quadGrad plaquetteHodge) (Q.ofInt 2) CommRingOps.zero x :=
    fun x => quadratic_pl_from_spectral_gap plaquetteHodge (Q.ofInt 2) h2pos
      (fun h => (plaquette_hodge_laplacian_spectral_bounds h).1) x
  have hconv := pl_iterated_geometric_convergence (quadEnergy plaquetteHodge) (quadGrad plaquetteHodge)
    (Q.ofInt 4) (Q.ofInt 2) CommRingOps.zero h4pos hrate_nn hSmAll hPLAll x₀ k
  rw [sub_zero, sub_zero, hrate_eq] at hconv
  exact hconv

/-- Theorem 5.4 (Pillar 2 Gauge-Fixing vs. Harmonic/Toron Obstruction Dichotomy):
    Simultaneously verifies (a) un-gauge-fixed `H_YM` has zero global gap, (b) filled-plaquette
    Hodge `Δ₁` recovers exact `[2, 4]` spectral sandwich, (c) unfilled-cycle `G = d₀ d₀ᵀ` retains
    harmonic zero mode `h = (1,1,1,1)`, and (d) quartic flat valley `t⁴` has no global PL constant. -/
theorem pillar2_gauge_fixing_vs_harmonic_dichotomy :
    (∀ mu : Q, fLt CommRingOps.zero mu →
      ¬ (∀ x : Vec 4 Q, OrderedFieldOps.le (CommRingOps.mul mu (normSq x)) (dot x (matVec plaquetteYM x)))) ∧
    (∀ x : Vec 4 Q,
      OrderedFieldOps.le (CommRingOps.mul (Q.ofInt 2) (normSq x)) (dot x (matVec plaquetteHodge x)) ∧
      OrderedFieldOps.le (dot x (matVec plaquetteHodge x)) (CommRingOps.mul (Q.ofInt 4) (normSq x))) ∧
    (∀ mu : Q, fLt CommRingOps.zero mu →
      ¬ (∀ x : Vec 4 Q, OrderedFieldOps.le (CommRingOps.mul mu (normSq x)) (dot x (matVec plaquetteGaugeFix x)))) ∧
    (∀ mu : Q, fLt CommRingOps.zero mu →
      ∃ t : Q, fLt CommRingOps.zero t ∧
        fLt (CommRingOps.mul fHalf (CommRingOps.mul (CommRingOps.mul (rNatCast 4) (rPow t 3))
                                                    (CommRingOps.mul (rNatCast 4) (rPow t 3))))
            (CommRingOps.mul mu (rPow t 4))) :=
  ⟨plaquette_ym_flat_mode_kills_gap.2.2,
   plaquette_hodge_laplacian_spectral_bounds,
   torus_cycle_harmonic_obstruction.2.2.2,
   fun mu hMu => quartic_toron_flat_valley_kills_pl mu hMu⟩

end Pillar2Synthesis

section Pillar3Synthesis

/-- Theorem 5.5 (Complete Finite-Space Information Divergence Hierarchy):
    For any strictly positive finite distributions `p, q` over an ordered field with logarithm `L`:
    `0 ≤ 2 TV(p, q)² ≤ D_KL(p ‖ q) ≤ χ²(p ‖ q)`. -/
theorem pillar3_information_divergence_hierarchy {F : Type} [OrderedFieldOps F]
    (L : OrderedLogOps F) {n : Nat} (p q : Vec n F)
    (hp : IsPosProbDist p) (hq : IsPosProbDist q) :
    OrderedFieldOps.le CommRingOps.zero (CommRingOps.mul fTwo (CommRingOps.mul (tvDist p q) (tvDist p q))) ∧
    OrderedFieldOps.le (CommRingOps.mul fTwo (CommRingOps.mul (tvDist p q) (tvDist p q))) (klDiv L p q) ∧
    OrderedFieldOps.le (klDiv L p q) (chi2Div p q) :=
  ⟨OrderedFieldOps.mul_nonneg (two_pos (F := F)).1 (sq_nonneg _),
   klDiv_pinsker_inequality L p q hp hq,
   klDiv_le_chi2Div L p q hp hq⟩

/-- Theorem 5.6 (Two-Sided Logical Independence of Mutual Information and Spectral Mass Gap):
    Over any linearly ordered field `F`, for ANY target gap `Δ > 0` and ANY `0 < ε ≤ 1`:
    (1) `hamZeroMI 0` has `Δ = 0` with pure product ground state `S_lin = 0` (`I = 0`);
    (2) `hamZeroMI ε` has unique pure product ground state `S_lin = 0` with gap `= ε`;
    (3) `hamBellGapped Δ` has exact spectral gap `= Δ` with maximally mixed reduced state `ρ_A = (1/2) I₂` (`S_lin = 1/2`). -/
theorem pillar3_mi_gap_logical_independence {F : Type} [OrderedFieldOps F]
    (Delta eps : F) (heps_pos : fLt CommRingOps.zero eps) (heps_le1 : OrderedFieldOps.le eps CommRingOps.one) :
    (matVec (hamZeroMI (CommRingOps.zero : F)) e0_4 = vecZero 4 ∧
     matVec (hamZeroMI (CommRingOps.zero : F)) e1_4 = vecZero 4 ∧
     linearEntropy2 (partialTraceB (rhoProduct00 (F := F))) = CommRingOps.zero) ∧
    (matVec (hamZeroMI eps) e1_4 = vecSmul eps e1_4 ∧
     ∀ w : Vec 4 F, w ⟨0, by omega⟩ = CommRingOps.zero →
       OrderedFieldOps.le (CommRingOps.mul eps (normSq w)) (dot w (matVec (hamZeroMI eps) w))) ∧
    (matVec (hamBellGapped Delta) vecBell = vecZero 4 ∧
     (∀ w : Vec 4 F, dot w vecBell = CommRingOps.zero →
       matVec (hamBellGapped Delta) w = vecSmul Delta w) ∧
     partialTraceB (projBell (F := F)) = matSmul fHalf (matId 2) ∧
     linearEntropy2 (partialTraceB (projBell (F := F))) = fHalf) := by
  have hA0 := zero_mi_zero_gap_witness (F := F)
  have hAe := zero_mi_arbitrary_small_gap_witness eps heps_pos heps_le1
  have hB := positive_gap_maximal_entanglement_witness Delta
  exact ⟨⟨hA0.1, hA0.2.1, hA0.2.2.2.2⟩, ⟨hAe.2.1, hAe.2.2⟩, ⟨hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2⟩⟩

/-- Theorem 5.7 (Conditional Gauge-Fixed Spectral-Gap to Gradient-Flow Convergence Bridge):
    Explicitly states the exact conditional interface: GIVEN symmetric `A` satisfying
    `μ ‖x‖² ≤ ⟨x, A x⟩ ≤ L ‖x‖²` (`0 < μ ≤ L`), discrete gradient flow at `η = 1/L`
    converges geometrically as `E_A(x_k) ≤ (1 - μ/L)^k E_A(x₀)`. -/
theorem conditional_gauge_fixed_flow_bridge {F : Type} [OrderedFieldOps F] {n : Nat}
    (A : Mat n F) (L mu : F)
    (hSym : IsSymMat A)
    (hL : fLt CommRingOps.zero L) (hMu : fLt CommRingOps.zero mu)
    (hRate : OrderedFieldOps.le CommRingOps.zero (rSub CommRingOps.one (CommRingOps.mul (FieldOps.inv L) mu)))
    (hLower : ∀ x : Vec n F, OrderedFieldOps.le (CommRingOps.mul mu (normSq x)) (dot x (matVec A x)))
    (hUpper : ∀ x : Vec n F, OrderedFieldOps.le (dot x (matVec A x)) (CommRingOps.mul L (normSq x)))
    (x₀ : Vec n F) (k : Nat) :
    OrderedFieldOps.le
      (quadEnergy A (gdIter (quadGrad A) (FieldOps.inv L) x₀ k))
      (CommRingOps.mul (rPow (rSub CommRingOps.one (CommRingOps.mul (FieldOps.inv L) mu)) k)
                       (quadEnergy A x₀)) := by
  have h := pl_iterated_geometric_convergence (quadEnergy A) (quadGrad A) L mu CommRingOps.zero
    hL hRate
    (fun x => quadratic_is_L_smooth A L hSym hUpper x)
    (fun x => quadratic_pl_from_spectral_gap A mu hMu hLower x)
    x₀ k
  rw [sub_zero, sub_zero] at h
  exact h

/-- Theorem 5.8 (Complete v1 Retraction & Finite-Dimensional Obstruction Synthesis):
    Bundles the three independent exact obstructions separating finite-dimensional
    anomaly algebra, discrete gradient-flow PL geometry, and quantum-information decay
    from any unconditional 4D continuum Yang-Mills mass-gap claim. -/
theorem v1_retraction_obstruction_summary :
    (IsOneDimEigenspace z2ElectricLinkHam (Q.ofInt (-5)) ∧
     matComm z2ElectricLinkHam pauliX ≠ matZero 2 ∧
     matComm z2ElectricLinkHam pauliZ ≠ matZero 2) ∧
    (¬ IsOneDimEigenspace toricLogicalHam (Q.ofInt (-1))) ∧
    (matMul plaquetteYM plaquetteD0 = matZero 4 ∧
     matVec plaquetteGaugeFix plaquetteHarmonicMode = vecZero 4) ∧
    (linearEntropy2 (partialTraceB (rhoProduct00 (F := Q))) = CommRingOps.zero ∧
     linearEntropy2 (partialTraceB (projBell (F := Q))) = fHalf) :=
  ⟨z2_electric_link_pf_witness,
   pillar1_z2_toric_code_logical_degeneracy.2.2.2.2.2,
   ⟨plaquette_gauge_invariance, torus_cycle_harmonic_obstruction.2.2.1⟩,
   ⟨zero_mi_zero_gap_witness.2.2.2.2, (positive_gap_maximal_entanglement_witness (Q.ofInt 1)).2.2.2.2.2⟩⟩

end Pillar3Synthesis

end ProjectiveAnomalyPLQI
