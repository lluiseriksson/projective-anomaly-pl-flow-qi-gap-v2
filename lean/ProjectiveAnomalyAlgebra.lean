/-
  ProjectiveAnomalyAlgebra.lean
  Pillar 1: Finite-Dimensional Central-Extension & Projective Anomaly Obstructions,
  Weyl-Heisenberg d-Fold Degeneracy, Perron-Frobenius Tension, Exact Z_2/Z_3 Witnesses,
  and Gauge-Commutant Block Splitting.
-/
import LinearAlgebraBase

namespace ProjectiveAnomalyPLQI

section CentralExtensionObstructions

/-- Theorem 2.1 (Wielandt-Wintner Finite-Dimensional Central-Extension No-Go):
    Over any linearly ordered field (characteristic 0), for any finite dimension `n ≥ 1`
    and any nonzero central charge `c ≠ 0`, NO `n × n` matrices satisfy `[A, B] = c I_n`. -/
theorem wielandt_wintner_central_extension_obstruction
    {F : Type} [OrderedFieldOps F] {n : Nat} (hn : 0 < n) {c : F} (hc : c ≠ CommRingOps.zero)
    (A B : Mat n F) (hcomm : matComm A B = matSmul c (matId n)) : False := by
  have htr0 : matTrace (matComm A B) = CommRingOps.zero := matTrace_commutator_zero A B
  rw [hcomm, matTrace_smul, matTrace_id] at htr0
  rcases mul_eq_zero_iff.mp htr0 with hc0 | hn0
  · exact hc hc0
  · exact natCast_ne_zero (F := F) hn hn0

/-- Theorem 2.2 (General Nonzero-Trace Central Obstruction):
    Over any commutative ring, if `tr(C) ≠ 0`, then `C` cannot be realized as a
    finite-dimensional matrix commutator `[A, B]`. -/
theorem central_extension_nonzero_trace_obstruction
    {R : Type} [CommRingOps R] {n : Nat} (A B C : Mat n R)
    (htr : matTrace C ≠ CommRingOps.zero) (hcomm : matComm A B = C) : False := by
  have h0 := matTrace_commutator_zero A B
  rw [hcomm] at h0
  exact htr h0

end CentralExtensionObstructions

section ProjectiveDegeneracy
variable {K : Type} [FieldOps K]

def IsEigenvec {n : Nat} (A : Mat n K) (lam : K) (v : Vec n K) : Prop :=
  v ≠ vecZero n ∧ matVec A v = vecSmul lam v

def IsInvertibleMat {n : Nat} (A : Mat n K) : Prop :=
  ∃ Ainv : Mat n K, matMul A Ainv = matId n ∧ matMul Ainv A = matId n

def IsOneDimEigenspace {n : Nat} (H : Mat n K) (E : K) : Prop :=
  ∃ v₀ : Vec n K, IsEigenvec H E v₀ ∧
    ∀ w : Vec n K, matVec H w = vecSmul E w → ∃ c : K, w = vecSmul c v₀

def IsLinIndep {n m : Nat} (vs : Fin m → Vec n K) : Prop :=
  ∀ cs : Fin m → K,
    (∀ i : Fin n, finSum (fun j : Fin m => CommRingOps.mul (cs j) (vs j i)) = CommRingOps.zero) →
    ∀ j : Fin m, cs j = CommRingOps.zero

theorem vecSmul_assoc {n : Nat} (a b : K) (v : Vec n K) :
    vecSmul a (vecSmul b v) = vecSmul (CommRingOps.mul a b) v := by
  funext i; unfold vecSmul; rw [CommRingOps.mul_assoc]

theorem vecSmul_zero_scalar {n : Nat} (v : Vec n K) :
    vecSmul (CommRingOps.zero : K) v = vecZero n := by
  funext i; unfold vecSmul vecZero; exact zero_mul (v i)

theorem vecSmul_one_scalar {n : Nat} (v : Vec n K) :
    vecSmul (CommRingOps.one : K) v = v := by
  funext i; unfold vecSmul; exact CommRingOps.one_mul (v i)

theorem vecSmul_inj_left {n : Nat} {a b : K} {v : Vec n K} (hv : v ≠ vecZero n)
    (heq : vecSmul a v = vecSmul b v) : a = b := by
  have hex : ∃ i : Fin n, v i ≠ CommRingOps.zero :=
    Classical.byContradiction fun hall => hv (funext fun i =>
      Classical.byContradiction fun hne => hall ⟨i, hne⟩)
  obtain ⟨i, hi⟩ := hex
  have hi_eq := congrFun heq i
  unfold vecSmul at hi_eq
  rw [CommRingOps.mul_comm a (v i), CommRingOps.mul_comm b (v i)] at hi_eq
  exact mul_left_cancel_ne_zero hi hi_eq

/-- Theorem 2.3: Any eigenvector of an invertible matrix has a nonzero eigenvalue. -/
theorem invertible_eigenvector_nonzero_eigenvalue {n : Nat} {U : Mat n K} {lam : K} {v : Vec n K}
    (hInv : IsInvertibleMat U) (hev : IsEigenvec U lam v) : lam ≠ CommRingOps.zero := by
  intro h0
  obtain ⟨Uinv, _, hVU⟩ := hInv
  have hv1 : matVec (matMul Uinv U) v = v := by rw [hVU, matVec_id]
  rw [matVec_mul, hev.2, h0, vecSmul_zero_scalar] at hv1
  have hz : matVec Uinv (vecZero n) = vecZero n := by
    funext i; unfold matVec vecZero
    rw [finSum_congr (fun j => mul_zero (Uinv i j)), finSum_zero]
  rw [hz] at hv1
  exact hev.1 hv1.symm

/-- Theorem 2.4 (Projective Pair No Common Eigenvector):
    If `U V = ω V U` with `ω ≠ 1`, then `U` and `V` share NO common eigenvector
    with nonzero eigenvalues. -/
theorem projective_pair_no_common_eigenvector {n : Nat} (U V : Mat n K) (omega lam mu : K)
    (hOm : omega ≠ CommRingOps.one) (hProj : matMul U V = matSmul omega (matMul V U))
    (v : Vec n K) (hU : IsEigenvec U lam v) (hV : IsEigenvec V mu v)
    (hlam : lam ≠ CommRingOps.zero) (hmu : mu ≠ CommRingOps.zero) : False := by
  have hlhs : matVec (matMul U V) v = vecSmul (CommRingOps.mul mu lam) v := by
    rw [matVec_mul, hV.2, matVec_smul, hU.2, vecSmul_assoc]
  have hrhs : matVec (matSmul omega (matMul V U)) v =
      vecSmul (CommRingOps.mul omega (CommRingOps.mul lam mu)) v := by
    rw [matSmul_matVec, matVec_mul, hU.2, matVec_smul, hV.2, vecSmul_assoc, vecSmul_assoc,
        CommRingOps.mul_assoc]
  rw [hProj] at hlhs
  rw [hrhs] at hlhs
  have hsc := vecSmul_inj_left hU.1 hlhs
  rw [CommRingOps.mul_comm mu lam] at hsc
  have hlm : CommRingOps.mul lam mu ≠ CommRingOps.zero := by
    intro h0
    rcases mul_eq_zero_iff.mp h0 with h1 | h2
    · exact hlam h1
    · exact hmu h2
  have h1 : CommRingOps.mul (CommRingOps.mul lam mu) omega =
            CommRingOps.mul (CommRingOps.mul lam mu) CommRingOps.one := by
    rw [CommRingOps.mul_comm _ omega, mul_one]; exact hsc
  exact hOm (mul_left_cancel_ne_zero hlm h1)

/-- Theorem 2.5 (Projective Symmetry Forces Ground-State Degeneracy):
    If `H` commutes with invertible operators `U, V` satisfying `U V = ω V U` (`ω ≠ 1`),
    then NO eigenspace of `H` can be 1-dimensional. -/
theorem projective_commuting_ham_forces_degeneracy {n : Nat}
    (H U V : Mat n K) (omega E : K)
    (hOm : omega ≠ CommRingOps.one)
    (hUinv : IsInvertibleMat U) (hVinv : IsInvertibleMat V)
    (hHU : matMul H U = matMul U H) (hHV : matMul H V = matMul V H)
    (hProj : matMul U V = matSmul omega (matMul V U))
    (h1D : IsOneDimEigenspace H E) : False := by
  obtain ⟨v₀, hv₀, huniq⟩ := h1D
  have hHUv : matVec H (matVec U v₀) = vecSmul E (matVec U v₀) := by
    rw [← matVec_mul, hHU, matVec_mul, hv₀.2, matVec_smul]
  have hHVv : matVec H (matVec V v₀) = vecSmul E (matVec V v₀) := by
    rw [← matVec_mul, hHV, matVec_mul, hv₀.2, matVec_smul]
  obtain ⟨lam, hlamEq⟩ := huniq (matVec U v₀) hHUv
  obtain ⟨mu, hmuEq⟩ := huniq (matVec V v₀) hHVv
  have hUev : IsEigenvec U lam v₀ := ⟨hv₀.1, hlamEq⟩
  have hVev : IsEigenvec V mu v₀ := ⟨hv₀.1, hmuEq⟩
  have hlamNz := invertible_eigenvector_nonzero_eigenvalue hUinv hUev
  have hmuNz := invertible_eigenvector_nonzero_eigenvalue hVinv hVev
  exact projective_pair_no_common_eigenvector U V omega lam mu hOm hProj v₀ hUev hVev hlamNz hmuNz

/-- Theorem 2.6 (Exact Perron-Frobenius Tension Theorem, Formalizing v1 Remark 2.5):
    At finite dimension, if `H` possesses a unique (1-dimensional) ground eigenspace `E`
    and invertible `U, V` satisfy `U V = ω V U` (`ω ≠ 1`), then at least one of `[H, U]`
    or `[H, V]` MUST be nonzero. -/
theorem perron_frobenius_projective_tension {n : Nat}
    (H U V : Mat n K) (omega E : K)
    (hOm : omega ≠ CommRingOps.one)
    (hUinv : IsInvertibleMat U) (hVinv : IsInvertibleMat V)
    (hProj : matMul U V = matSmul omega (matMul V U))
    (h1D : IsOneDimEigenspace H E) :
    matComm H U ≠ matZero n ∨ matComm H V ≠ matZero n := by
  exact Classical.byContradiction fun hnot => by
    have hHU0 : matComm H U = matZero n :=
      Classical.byContradiction fun hne => hnot (Or.inl hne)
    have hHV0 : matComm H V = matZero n :=
      Classical.byContradiction fun hne => hnot (Or.inr hne)
    have hHU : matMul H U = matMul U H := by
      funext i j
      have hij := congrFun (congrFun hHU0 i) j
      exact sub_eq_zero_iff.mp hij
    have hHV : matMul H V = matMul V H := by
      funext i j
      have hij := congrFun (congrFun hHV0 i) j
      exact sub_eq_zero_iff.mp hij
    exact projective_commuting_ham_forces_degeneracy H U V omega E hOm hUinv hVinv hHU hHV hProj h1D

/-- Helper: If `U` commutes with `H`, `U^k` commutes with `H` for all `k`. -/
theorem matPow_comm {n : Nat} (H V : Mat n K) (hHV : matMul H V = matMul V H) (k : Nat) :
    matMul H (matPow V k) = matMul (matPow V k) H := by
  induction k with
  | zero => simp only [matPow, matMul_id_left, matMul_id_right]
  | succ m ih =>
    simp only [matPow]
    rw [← matMul_assoc, ih, matMul_assoc, hHV, ← matMul_assoc]

/-- Helper: Invertibility is preserved under matrix powers. -/
theorem matPow_invertible {n : Nat} {V : Mat n K} (hInv : IsInvertibleMat V) (k : Nat) :
    IsInvertibleMat (matPow V k) := by
  obtain ⟨Vinv, hVV, hVinvV⟩ := hInv
  induction k with
  | zero => exact ⟨matId n, matMul_id_left _, matMul_id_left _⟩
  | succ m ih =>
    obtain ⟨W, h1, h2⟩ := ih
    refine ⟨matMul Vinv W, ?_, ?_⟩
    · simp only [matPow]
      rw [matMul_assoc, ← matMul_assoc V Vinv W, hVV, matMul_id_left, h1]
    · simp only [matPow]
      rw [matMul_assoc, ← matMul_assoc W (matPow V m) V, h2, matMul_id_left, hVinvV]

theorem matVec_invertible_ne_zero {n : Nat} {A : Mat n K} {v : Vec n K}
    (hInv : IsInvertibleMat A) (hv : v ≠ vecZero n) : matVec A v ≠ vecZero n := by
  intro hz
  obtain ⟨Ainv, _, hAA⟩ := hInv
  have h1 : matVec (matMul Ainv A) v = v := by rw [hAA, matVec_id]
  rw [matVec_mul, hz] at h1
  have hz2 : matVec Ainv (vecZero n) = vecZero n := by
    funext i; unfold matVec vecZero
    rw [finSum_congr (fun j => mul_zero (Ainv i j)), finSum_zero]
  rw [hz2] at h1
  exact hv h1.symm

/-- Theorem 2.7 (Weyl-Heisenberg Ladder Commutation):
    If `U V = ω V U`, then for every `k : Nat`, `U V^k = ω^k V^k U`. -/
theorem weyl_heisenberg_power_comm {n : Nat} (U V : Mat n K) (omega : K)
    (hProj : matMul U V = matSmul omega (matMul V U)) (k : Nat) :
    matMul U (matPow V k) = matSmul (rPow omega k) (matMul (matPow V k) U) := by
  induction k with
  | zero =>
    simp only [matPow, rPow, matMul_id_left, matMul_id_right]
    funext i j; unfold matSmul; rw [CommRingOps.one_mul]
  | succ m ih =>
    simp only [matPow, rPow]
    rw [← matMul_assoc, ih, matMul_smul_left, matMul_assoc, hProj,
        matMul_smul_right, ← matMul_assoc]
    funext i j; unfold matSmul; rw [CommRingOps.mul_assoc]

/-- Theorem 2.8 (Weyl-Heisenberg Eigenvalue Ladder):
    If `U V = ω V U`, `H V = V H`, `H v = E v`, and `U v = λ v`, then for every `k : Nat`,
    `V^k v` is an eigenvector of `H` with eigenvalue `E` AND an eigenvector of `U` with
    eigenvalue `ω^k λ`. -/
theorem weyl_heisenberg_ladder_eigenvec {n : Nat} (H U V : Mat n K) (omega E lam : K)
    (v : Vec n K) (hVinv : IsInvertibleMat V)
    (hHV : matMul H V = matMul V H)
    (hProj : matMul U V = matSmul omega (matMul V U))
    (hHv : IsEigenvec H E v) (hUv : matVec U v = vecSmul lam v) (k : Nat) :
    IsEigenvec H E (matVec (matPow V k) v) ∧
    IsEigenvec U (CommRingOps.mul (rPow omega k) lam) (matVec (matPow V k) v) := by
  have hnz : matVec (matPow V k) v ≠ vecZero n :=
    matVec_invertible_ne_zero (matPow_invertible hVinv k) hHv.1
  constructor
  · refine ⟨hnz, ?_⟩
    rw [← matVec_mul, matPow_comm H V hHV k, matVec_mul, hHv.2, matVec_smul]
  · refine ⟨hnz, ?_⟩
    rw [← matVec_mul, weyl_heisenberg_power_comm U V omega hProj k,
        matSmul_matVec, matVec_mul, hUv, matVec_smul, vecSmul_assoc]

/-- Theorem 2.9 (Linear Independence of Eigenvectors with Pairwise Distinct Eigenvalues):
    Over any field `K` and for any `m, n : Nat`, eigenvectors of `U` with pairwise distinct
    eigenvalues are linearly independent. -/
theorem distinct_eigenvectors_linearly_independent {n m : Nat}
    (U : Mat n K) (lams : Fin m → K) (vs : Fin m → Vec n K)
    (hev : ∀ j : Fin m, IsEigenvec U (lams j) (vs j))
    (hdist : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → lams j₁ ≠ lams j₂) :
    IsLinIndep vs := by
  induction m with
  | zero =>
    intro cs _ j; exact Fin.elim0 j
  | succ k ih =>
    intro cs hsum
    -- Apply `(U - lams (Fin.last k) I)` to `∑_{j=0}^k c_j v_j = 0` to eliminate `j = last k`.
    have hUsum : ∀ i : Fin n,
        finSum (fun j : Fin (k + 1) => CommRingOps.mul (cs j) (matVec U (vs j) i)) = CommRingOps.zero := by
      intro i
      have h0 : matVec U (fun r => finSum (fun j : Fin (k + 1) => CommRingOps.mul (cs j) (vs j r))) i = CommRingOps.zero := by
        have hvec0 : (fun r : Fin n => finSum (fun j : Fin (k + 1) => CommRingOps.mul (cs j) (vs j r))) = vecZero n := by
          funext r; exact hsum r
        rw [hvec0]; unfold matVec vecZero
        rw [finSum_congr (fun r => mul_zero (U i r)), finSum_zero]
      have hlin : matVec U (fun r => finSum (fun j : Fin (k + 1) => CommRingOps.mul (cs j) (vs j r))) i =
                  finSum (fun j : Fin (k + 1) => CommRingOps.mul (cs j) (matVec U (vs j) i)) := by
        unfold matVec
        calc finSum (fun r => CommRingOps.mul (U i r) (finSum (fun j => CommRingOps.mul (cs j) (vs j r))))
            = finSum (fun r => finSum (fun j => CommRingOps.mul (U i r) (CommRingOps.mul (cs j) (vs j r)))) := by
              apply finSum_congr; intro r; rw [← finSum_mul_left]
          _ = finSum (fun j => finSum (fun r => CommRingOps.mul (U i r) (CommRingOps.mul (cs j) (vs j r)))) := by
              rw [finSum_comm]
          _ = finSum (fun j => finSum (fun r => CommRingOps.mul (cs j) (CommRingOps.mul (U i r) (vs j r)))) := by
              apply finSum_congr; intro j; apply finSum_congr; intro r; rw [mul_left_comm]
          _ = finSum (fun j => CommRingOps.mul (cs j) (finSum (fun r => CommRingOps.mul (U i r) (vs j r)))) := by
              apply finSum_congr; intro j; rw [finSum_mul_left]
      rw [← hlin]; exact h0
    have helim : ∀ i : Fin n,
        finSum (fun j : Fin k =>
          CommRingOps.mul (CommRingOps.mul (cs j.castSucc) (rSub (lams j.castSucc) (lams (Fin.last k))))
                          (vs j.castSucc i)) = CommRingOps.zero := by
      intro i
      have h1 := hUsum i
      have h2 := congrArg (CommRingOps.mul (lams (Fin.last k))) (hsum i)
      rw [mul_zero] at h2
      have hsub : rSub (finSum (fun j : Fin (k + 1) => CommRingOps.mul (cs j) (matVec U (vs j) i)))
                       (CommRingOps.mul (lams (Fin.last k))
                         (finSum (fun j : Fin (k + 1) => CommRingOps.mul (cs j) (vs j i)))) = CommRingOps.zero := by
        rw [h1, h2, sub_self]
      rw [← finSum_mul_left, ← finSum_sub] at hsub
      have hrewrite :
          finSum (fun j : Fin (k + 1) =>
            rSub (CommRingOps.mul (cs j) (matVec U (vs j) i))
                 (CommRingOps.mul (lams (Fin.last k)) (CommRingOps.mul (cs j) (vs j i)))) =
          finSum (fun j : Fin (k + 1) =>
            CommRingOps.mul (CommRingOps.mul (cs j) (rSub (lams j) (lams (Fin.last k)))) (vs j i)) := by
        apply finSum_congr; intro j
        have hevj := congrFun (hev j).2 i
        unfold vecSmul at hevj
        rw [hevj, mul_sub, sub_mul, CommRingOps.mul_assoc,
            CommRingOps.mul_assoc (cs j) (lams (Fin.last k)) (vs j i),
            mul_left_comm (lams (Fin.last k)) (cs j) (vs j i)]
      rw [hrewrite] at hsub
      simp only [finSum] at hsub
      rw [sub_self, mul_zero, zero_mul, add_zero] at hsub
      exact hsub
    have hprev := ih (fun j => lams j.castSucc) (fun j => vs j.castSucc)
      (fun j => hev j.castSucc)
      (fun j₁ j₂ hne => hdist j₁.castSucc j₂.castSucc (fun h => hne (Fin.castSucc_inj.mp h)))
      (fun j => CommRingOps.mul (cs j.castSucc) (rSub (lams j.castSucc) (lams (Fin.last k))))
      helim
    have hcs_init : ∀ j : Fin k, cs j.castSucc = CommRingOps.zero := by
      intro j
      have hp := hprev j
      rcases mul_eq_zero_iff.mp hp with hc0 | hdiff0
      · exact hc0
      · exfalso
        have hne : j.castSucc ≠ Fin.last k := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        exact hdist j.castSucc (Fin.last k) hne (sub_eq_zero_iff.mp hdiff0)
    have hlast : cs (Fin.last k) = CommRingOps.zero := by
      have hvec : vecSmul (cs (Fin.last k)) (vs (Fin.last k)) = vecZero n := by
        funext i
        have hi := hsum i
        simp only [finSum] at hi
        have hz : finSum (fun j : Fin k => CommRingOps.mul (cs j.castSucc) (vs j.castSucc i)) = CommRingOps.zero := by
          rw [finSum_congr (fun j => by rw [hcs_init j, zero_mul]), finSum_zero]
        rw [hz, CommRingOps.zero_add] at hi
        exact hi
      have h0 := vecSmul_zero_scalar (vs (Fin.last k))
      rw [← h0] at hvec
      exact vecSmul_inj_left (hev (Fin.last k)).1 hvec
    intro j
    by_cases hj : j = Fin.last k
    · rw [hj]; exact hlast
    · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      exact hcs_init j'

/-- Theorem 2.10 (Weyl-Heisenberg Exact d-Fold Spectral Degeneracy):
    If `U V = ω V U` where `ω` has multiplicative order at least `d` (`ω ≠ 0`, `∀ 0 < r < d, ω^r ≠ 1`),
    `U, V` are invertible, `[H, V] = 0`, `H v = E v` (`v ≠ 0`), and `U v = λ v`, then the `d` vectors
    `w_k = V^k v` (`k : Fin d`) ALL lie in `Ker(H - E I)` and are linearly independent (`dim ≥ d`). -/
theorem weyl_heisenberg_d_fold_degeneracy {n d : Nat}
    (H U V : Mat n K) (omega E lam : K) (v : Vec n K)
    (hUinv : IsInvertibleMat U) (hVinv : IsInvertibleMat V)
    (hOmNz : omega ≠ CommRingOps.zero)
    (hOrder : ∀ r : Nat, 0 < r → r < d → rPow omega r ≠ CommRingOps.one)
    (hHV : matMul H V = matMul V H)
    (hProj : matMul U V = matSmul omega (matMul V U))
    (hHv : IsEigenvec H E v) (hUv : matVec U v = vecSmul lam v) :
    (∀ k : Fin d, IsEigenvec H E (matVec (matPow V k.val) v)) ∧
    IsLinIndep (fun k : Fin d => matVec (matPow V k.val) v) := by
  have hlamNz : lam ≠ CommRingOps.zero :=
    invertible_eigenvector_nonzero_eigenvalue hUinv ⟨hHv.1, hUv⟩
  have hladder := fun k : Fin d =>
    weyl_heisenberg_ladder_eigenvec H U V omega E lam v hVinv hHV hProj hHv hUv k.val
  constructor
  · intro k; exact (hladder k).1
  · apply distinct_eigenvectors_linearly_independent U
      (fun k : Fin d => CommRingOps.mul (rPow omega k.val) lam)
      (fun k : Fin d => matVec (matPow V k.val) v)
      (fun k => (hladder k).2)
    intro j₁ j₂ hne heq
    have hpowEq : rPow omega j₁.val = rPow omega j₂.val := by
      rw [CommRingOps.mul_comm (rPow omega j₁.val) lam,
          CommRingOps.mul_comm (rPow omega j₂.val) lam] at heq
      exact mul_left_cancel_ne_zero hlamNz heq
    have hvalNe : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
    by_cases hlt : j₁.val < j₂.val
    · let r := j₂.val - j₁.val
      have hr_pos : 0 < r := by omega
      have hr_lt : r < d := by have := j₂.isLt; omega
      have hadd : j₁.val + r = j₂.val := by omega
      rw [← hadd, rPow_add] at hpowEq
      have h1 : CommRingOps.mul (rPow omega j₁.val) (rPow omega r) =
                CommRingOps.mul (rPow omega j₁.val) CommRingOps.one := by
        rw [mul_one]; exact hpowEq.symm
      exact hOrder r hr_pos hr_lt (mul_left_cancel_ne_zero (rPow_ne_zero hOmNz j₁.val) h1)
    · let r := j₁.val - j₂.val
      have hr_pos : 0 < r := by omega
      have hr_lt : r < d := by have := j₁.isLt; omega
      have hadd : j₂.val + r = j₁.val := by omega
      rw [← hadd, rPow_add] at hpowEq
      have h1 : CommRingOps.mul (rPow omega j₂.val) (rPow omega r) =
                CommRingOps.mul (rPow omega j₂.val) CommRingOps.one := by
        rw [mul_one]; exact hpowEq
      exact hOrder r hr_pos hr_lt (mul_left_cancel_ne_zero (rPow_ne_zero hOmNz j₂.val) h1)

end ProjectiveDegeneracy

section GaugeCommutantBlockSplitting
variable {R : Type} [CommRingOps R]

/-- Theorem 2.11 (Gauge-Commutant Orthogonal Block Splitting):
    If `P` is a projector (`P² = P`) commuting with `H` (`H P = P H`), and `Q = I - P`,
    then `Q² = Q`, `P Q = Q P = 0`, off-diagonal blocks `P H Q = Q H P = 0`, and
    `H = P H P + Q H Q`. -/
theorem projector_commutant_block_split {n : Nat} (H P : Mat n R)
    (hIdem : matMul P P = P) (hComm : matMul H P = matMul P H) :
    let Q := matSub (matId n) P
    matMul Q Q = Q ∧
    matMul P Q = matZero n ∧
    matMul Q P = matZero n ∧
    matMul (matMul P H) Q = matZero n ∧
    matMul (matMul Q H) P = matZero n ∧
    matAdd (matMul (matMul P H) P) (matMul (matMul Q H) Q) = H := by
  intro Q
  have hmatMul_sub_right : ∀ A B C : Mat n R,
      matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
    intro A B C; funext i j; unfold matMul matSub
    rw [← finSum_sub]; apply finSum_congr; intro k; exact mul_sub _ _ _
  have hmatMul_sub_left : ∀ A B C : Mat n R,
      matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
    intro A B C; funext i j; unfold matMul matSub
    rw [← finSum_sub]; apply finSum_congr; intro k; exact sub_mul _ _ _
  have hPQ : matMul P Q = matZero n := by
    dsimp only [Q]
    rw [hmatMul_sub_right, matMul_id_right, hIdem]
    funext i j; exact sub_self (P i j)
  have hQP : matMul Q P = matZero n := by
    dsimp only [Q]
    rw [hmatMul_sub_left, matMul_id_left, hIdem]
    funext i j; exact sub_self (P i j)
  have hQQ : matMul Q Q = Q := by
    dsimp only [Q]
    rw [hmatMul_sub_left, matMul_id_left]
    change matSub Q (matMul P Q) = Q
    rw [hPQ]; funext i j; exact sub_zero (Q i j)
  have hPHQ : matMul (matMul P H) Q = matZero n := by
    rw [← hComm, matMul_assoc, hPQ]
    funext i j; unfold matMul matZero
    rw [finSum_congr (fun k => mul_zero (H i k)), finSum_zero]
  have hQHP : matMul (matMul Q H) P = matZero n := by
    rw [matMul_assoc, hComm, ← matMul_assoc, hQP]
    funext i j; unfold matMul matZero
    rw [finSum_congr (fun k => zero_mul (H k j)), finSum_zero]
  have hsum : matAdd (matMul (matMul P H) P) (matMul (matMul Q H) Q) = H := by
    have hPHP : matMul (matMul P H) P = matMul H P := by
      rw [← hComm, matMul_assoc, hIdem]
    have hHQ : matMul H Q = matMul Q H := by
      dsimp only [Q]
      rw [hmatMul_sub_right, hmatMul_sub_left, matMul_id_right, matMul_id_left, hComm]
    have hQHQ : matMul (matMul Q H) Q = matMul H Q := by
      rw [← hHQ, matMul_assoc, hQQ]
    rw [hPHP, hQHQ]
    dsimp only [Q]
    rw [hmatMul_sub_right, matMul_id_right]
    funext i j; unfold matAdd matSub rSub
    rw [CommRingOps.add_comm (matMul H P i j), CommRingOps.add_assoc, neg_add, add_zero]
  exact ⟨hQQ, hPQ, hQP, hPHQ, hQHP, hsum⟩

/-- Theorem 2.12 (Casimir Sector Scalar Commutation):
    Any Casimir operator `C = c₁ P + c₂ (I - P)` built from a gauge-invariant sector projector `P`
    commutes identically with every gauge-invariant Hamiltonian `H` (`[H, P] = 0 → [C, H] = 0`). -/
theorem casimir_scalar_sector_commutes {n : Nat} (H P : Mat n R) (c₁ c₂ : R)
    (hComm : matMul H P = matMul P H) :
    let C := matAdd (matSmul c₁ P) (matSmul c₂ (matSub (matId n) P))
    matComm C H = matZero n := by
  intro C
  have hmul_add_l : ∀ A B D : Mat n R, matMul (matAdd A B) D = matAdd (matMul A D) (matMul B D) := by
    intro A B D; funext i j; unfold matMul matAdd
    rw [← finSum_add]; apply finSum_congr; intro k; exact right_distrib _ _ _
  have hmul_add_r : ∀ D A B : Mat n R, matMul D (matAdd A B) = matAdd (matMul D A) (matMul D B) := by
    intro D A B; funext i j; unfold matMul matAdd
    rw [← finSum_add]; apply finSum_congr; intro k; exact CommRingOps.left_distrib _ _ _
  have hmul_sub_l : ∀ A B D : Mat n R, matMul (matSub A B) D = matSub (matMul A D) (matMul B D) := by
    intro A B D; funext i j; unfold matMul matSub
    rw [← finSum_sub]; apply finSum_congr; intro k; exact sub_mul _ _ _
  have hmul_sub_r : ∀ D A B : Mat n R, matMul D (matSub A B) = matSub (matMul D A) (matMul D B) := by
    intro D A B; funext i j; unfold matMul matSub
    rw [← finSum_sub]; apply finSum_congr; intro k; exact mul_sub _ _ _
  have hCH : matMul C H = matMul H C := by
    dsimp only [C]
    rw [hmul_add_l, hmul_add_r, matMul_smul_left, matMul_smul_left,
        matMul_smul_right, matMul_smul_right, hmul_sub_l, hmul_sub_r,
        matMul_id_left, matMul_id_right, hComm]
  unfold matComm; rw [hCH]
  funext i j; exact sub_self _

end GaugeCommutantBlockSplitting

/-! ### Concrete Exact Rational (`Z_2`) and Cyclotomic (`Z_3`) Witnesses -/

section ConcreteWitnesses

def pauliX : Mat 2 Q := fun i j =>
  if i = j then Q.ofInt 0 else Q.ofInt 1

def pauliZ : Mat 2 Q := fun i j =>
  if i = j then (if i.val = 0 then Q.ofInt 1 else Q.ofInt (-1)) else Q.ofInt 0

private theorem q_eq_eval {a b : QRaw} (h : a.num * (b.den : Int) = b.num * (a.den : Int)) :
    (Quotient.mk qSetoid a : Q) = Quotient.mk qSetoid b :=
  Quotient.sound h

/-- Theorem 2.13 (Exact Z_2 Pauli Clock-Shift Projective Algebra over Q):
    `X Z = (-1) Z X`, `X² = I₂`, `Z² = I₂`, `tr(X) = tr(Z) = 0`. -/
theorem pauli_xz_projective_algebra :
    matMul pauliX pauliZ = matSmul (Q.ofInt (-1)) (matMul pauliZ pauliX) ∧
    matMul pauliX pauliX = matId 2 ∧
    matMul pauliZ pauliZ = matId 2 ∧
    matTrace pauliX = CommRingOps.zero ∧
    matTrace pauliZ = CommRingOps.zero := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      exact Quotient.sound rfl
  · funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      exact Quotient.sound rfl
  · funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      exact Quotient.sound rfl
  · exact Quotient.sound rfl
  · exact Quotient.sound rfl

/-- Concrete Pythagorean 2×2 Z_2 electric-magnetic link Hamiltonian `H = -3 X - 4 Z`
    with exact rational eigenvalues `-5` (unique ground state `(3, 1)`) and `+5` (`(1, -3)`). -/
def z2ElectricLinkHam : Mat 2 Q := fun i j =>
  match i.val, j.val with
  | 0, 0 => Q.ofInt (-4)
  | 0, 1 => Q.ofInt (-3)
  | 1, 0 => Q.ofInt (-3)
  | 1, 1 => Q.ofInt 4
  | _, _ => Q.ofInt 0

def z2GroundVec : Vec 2 Q := fun i =>
  if i.val = 0 then Q.ofInt 3 else Q.ofInt 1

/-- Theorem 2.14 (Concrete Finite-Volume PF-Tension Witness over Q):
    `H = -3 X - 4 Z` has an exact 1-dimensional ground eigenspace at `E₀ = -5` spanned by `(3, 1)`,
    while `[H, X] ≠ 0` and `[H, Z] ≠ 0` strictly (realizing Theorem 2.6 concretely). -/
theorem z2_electric_link_pf_witness :
    IsOneDimEigenspace z2ElectricLinkHam (Q.ofInt (-5)) ∧
    matComm z2ElectricLinkHam pauliX ≠ matZero 2 ∧
    matComm z2ElectricLinkHam pauliZ ≠ matZero 2 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨z2GroundVec, ⟨?_, ?_⟩, ?_⟩
    · intro h0
      have h1 := congrFun h0 ⟨1, by omega⟩
      have hq : qEquiv ⟨1, 1, by omega⟩ ⟨0, 1, by omega⟩ := Quotient.exact h1
      unfold qEquiv at hq; simp at hq
    · funext i
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ => exact Quotient.sound rfl
    · intro w hw
      refine ⟨w ⟨1, by omega⟩, ?_⟩
      have hrow0 := congrFun hw ⟨0, by omega⟩
      simp only [matVec, vecSmul, finSum, z2ElectricLinkHam] at hrow0
      funext i
      match i with
      | ⟨0, _⟩ =>
        have hc0 : (Fin.last 0).castSucc = (⟨0, by omega⟩ : Fin 2) := rfl
        have hc1 : Fin.last 1 = (⟨1, by omega⟩ : Fin 2) := rfl
        have hrow0' :
            CommRingOps.add (CommRingOps.mul (Q.ofInt (-4)) (w ⟨0, by omega⟩))
                            (CommRingOps.mul (Q.ofInt (-3)) (w ⟨1, by omega⟩)) =
            CommRingOps.mul (Q.ofInt (-5)) (w ⟨0, by omega⟩) := by
          simpa only [hc0, hc1, Fin.val_castSucc, Fin.val_last, CommRingOps.zero_add] using hrow0
        change w ⟨0, by omega⟩ = CommRingOps.mul (w ⟨1, by omega⟩) (Q.ofInt 3)
        generalize w ⟨0, by omega⟩ = a at hrow0' ⊢
        generalize w ⟨1, by omega⟩ = b at hrow0' ⊢
        refine Quotient.inductionOn₂ a b (fun ra rb heq => Quotient.sound ?_) hrow0'
        have hq : qEquiv _ _ := Quotient.exact heq
        change qEquiv _ _
        unfold qEquiv Q.addRaw Q.mulRaw at hq
        unfold qEquiv Q.mulRaw
        simp only [Int.natCast_mul] at hq ⊢
        have hrap := ra.den_pos
        have hda : (ra.den : Int) ≠ 0 := by omega
        have hmul : (ra.num * (rb.den : Int)) * (ra.den : Int) =
                    (3 * rb.num * (ra.den : Int)) * (ra.den : Int) := by grind
        have heq_main := Int.eq_of_mul_eq_mul_right hda hmul
        grind
      | ⟨1, _⟩ =>
        change w ⟨1, by omega⟩ = CommRingOps.mul (w ⟨1, by omega⟩) (Q.ofInt 1)
        exact (mul_one _).symm
  · intro h0
    have h00 := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨1, by omega⟩
    have hq : qEquiv _ _ := Quotient.exact h00
    unfold qEquiv Q.addRaw Q.negRaw Q.mulRaw at hq; simp at hq
  · intro h0
    have h01 := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨1, by omega⟩
    have hq : qEquiv _ _ := Quotient.exact h01
    unfold qEquiv Q.addRaw Q.negRaw Q.mulRaw at hq; simp at hq

/-- Primitive cube root of unity `ω = 0 + 1·ω ∈ EisensteinQ = Q[ω₃]`. -/
def omega3 : EisensteinQ := ⟨Q.ofInt 0, Q.ofInt 1⟩

def omega3Sq : EisensteinQ := ⟨Q.ofInt (-1), Q.ofInt (-1)⟩

/-- Exact 3×3 Z_3 clock matrix `diag(1, ω, ω²)` over `Q[ω₃]`. -/
def clockZ3 : Mat 3 EisensteinQ := fun i j =>
  if i.val = j.val then
    match i.val with
    | 0 => CommRingOps.one
    | 1 => omega3
    | _ => omega3Sq
  else CommRingOps.zero

/-- Exact 3×3 Z_3 cyclic shift matrix over `Q[ω₃]`. -/
def shiftX3 : Mat 3 EisensteinQ := fun i j =>
  match i.val, j.val with
  | 0, 1 | 1, 2 | 2, 0 => CommRingOps.one
  | _, _ => CommRingOps.zero

private theorem eisenstein_eq_by_q {a b : EisensteinQ}
    (h1 : a.re = b.re) (h2 : a.om = b.om) : a = b := by
  cases a; cases b; simp only at h1 h2; rw [h1, h2]

/-- Theorem 2.15 (Exact Z_3 Weyl-Heisenberg Clock-Shift Algebra over `Q[ω₃]`):
    `omega3` has exact multiplicative order 3 (`ω ≠ 1`, `ω² ≠ 1`, `ω³ = 1`),
    `shiftX3 * clockZ3 = ω * clockZ3 * shiftX3`, `clockZ3³ = I₃`, and `shiftX3³ = I₃`. -/
theorem z3_clock_shift_projective_algebra :
    omega3 ≠ CommRingOps.one ∧
    rPow omega3 2 ≠ CommRingOps.one ∧
    rPow omega3 3 = CommRingOps.one ∧
    matMul shiftX3 clockZ3 = matSmul omega3 (matMul clockZ3 shiftX3) ∧
    matPow clockZ3 3 = matId 3 ∧
    matPow shiftX3 3 = matId 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hre := congrArg EisensteinQ.re h
    have hq : qEquiv _ _ := Quotient.exact hre
    unfold qEquiv at hq; simp at hq
  · intro h
    have hom := congrArg EisensteinQ.om h
    have hq : qEquiv _ _ := Quotient.exact hom
    unfold qEquiv Q.addRaw Q.negRaw Q.mulRaw at hq; simp at hq
  · apply eisenstein_eq_by_q <;> (apply Quotient.sound; change qEquiv _ _; rfl)
  · funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      apply eisenstein_eq_by_q <;> (apply Quotient.sound; change qEquiv _ _; rfl)
  · funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      apply eisenstein_eq_by_q <;> (simp only [matId, Fin.mk.injEq]; apply Quotient.sound; change qEquiv _ _; rfl)
  · funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      apply eisenstein_eq_by_q <;> (simp only [matId, Fin.mk.injEq]; apply Quotient.sound; change qEquiv _ _; rfl)

end ConcreteWitnesses

end ProjectiveAnomalyPLQI
