module

public import E32.Main
public import E32.DefsMore

/-!
# OQM E32, further claims: basic tools

* The trace norm of the partial transpose of `|ψ⟩⟨ψ|` is at most `(∑_k s_k)²`, where `s_k` are the
  norms of the rows `ψ(k, ·)`: write the partial transpose as a sum of rank-one matrices and use the
  triangle inequality. With the lower bound of `E32/Schmidt.lean`, for orthogonal rows
  `N_A = ((∑_k s_k)² - 1) / 2` exactly (`negativity_pureState_of_orthogonal`).
* Conjugation by an isometry `1 ⊗ X` on the second party commutes with the partial transpose on the
  first party and does not change the trace norm, hence not the negativity
  (`negativity_one_kron_conj`).
* Exchanging `B` and `C` exchanges `N_AB` and `N_AC` and keeps `N_A` (`swapBC`).
* A pure state has `N_A = 0` exactly when it is a product across `A|BC`
  (`negativity_pureState_pos_of_not_product`, `negativity_pureState_eq_zero_of_product`).
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E32

section UpperBound

variable {A Y : Type*} [Fintype A] [Fintype Y] [DecidableEq A] [DecidableEq Y]

omit [Fintype Y] [DecidableEq Y] in
/-- The partial transpose of `|ψ⟩⟨ψ|` as a sum of rank-one matrices. -/
theorem partialTranspose_pure_eq_sum (ψ : A × Y → ℂ) :
    partialTranspose (of fun p q => ψ p * star (ψ q) : Matrix (A × Y) (A × Y) ℂ) =
      ∑ i, ∑ j, vecMulVec (fun p : A × Y => if p.1 = i then ψ (j, p.2) else 0)
        (fun q : A × Y => if q.1 = j then star (ψ (i, q.2)) else 0) := by
  ext ⟨a, y⟩ ⟨a', y'⟩
  simp only [partialTranspose, of_apply, Matrix.sum_apply, vecMulVec_apply, ite_mul, mul_ite,
    zero_mul, mul_zero]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a']
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

/-- **Upper bound**: `‖ψ^{T_A}‖₁ ≤ (∑_k s_k)²` for every vector `ψ` on `A × Y`. -/
theorem traceNorm_pt_pure_le (ψ : A × Y → ℂ) :
    traceNorm (partialTranspose (of fun p q => ψ p * star (ψ q) : Matrix (A × Y) (A × Y) ℂ)) ≤
      (∑ k, weight ψ k) ^ 2 := by
  rw [partialTranspose_pure_eq_sum]
  refine (traceNorm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => traceNorm_sum_le _ _).trans (le_of_eq ?_)
  have hn : ∀ i j, traceNorm (vecMulVec (fun p : A × Y => if p.1 = i then ψ (j, p.2) else 0)
      (fun q : A × Y => if q.1 = j then star (ψ (i, q.2)) else 0)) = weight ψ j * weight ψ i := by
    intro i j
    rw [traceNorm_vecMulVec, weight, weight]
    congr 2
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
  simp only [hn]
  rw [sq, Finset.sum_mul_sum, Finset.sum_comm]

/-- For orthogonal rows, `‖ψ^{T_A}‖₁ = (∑_k s_k)²`. -/
theorem traceNorm_pt_pure_eq (ψ : A × Y → ℂ)
    (horth : ∀ k l, k ≠ l → ∑ y, ψ (k, y) * star (ψ (l, y)) = 0) :
    traceNorm (partialTranspose (of fun p q => ψ p * star (ψ q) : Matrix (A × Y) (A × Y) ℂ)) =
      (∑ k, weight ψ k) ^ 2 :=
  le_antisymm (traceNorm_pt_pure_le ψ) (sq_sum_weight_le_traceNorm ψ horth)

end UpperBound

section Pure

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
/-- `∑_k s_k² = ∑ |ψ|²`. -/
theorem sum_weight_sq (ψ : A × B × C → ℂ) : ∑ k, weight ψ k ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
  simp only [weight_sq]
  exact (Fintype.sum_prod_type fun x : A × B × C => ‖ψ x‖ ^ 2).symm

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
/-- A unit vector has `Tr |ψ⟩⟨ψ| = 1`. -/
theorem trace_pureState_eq_one {ψ : A × B × C → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    (pureState ψ).trace = 1 := by
  rw [trace_pureState, hψ, Complex.ofReal_one]

/-- `N_A = ((∑_k s_k)² - 1) / 2` for a unit vector with orthogonal rows. -/
theorem negativity_pureState_of_orthogonal (ψ : A × B × C → ℂ)
    (horth : ∀ k l, k ≠ l → ∑ y, ψ (k, y) * star (ψ (l, y)) = 0) :
    negativity (pureState ψ) = ((∑ k, weight ψ k) ^ 2 - 1) / 2 := by
  unfold negativity
  rw [show partialTranspose (pureState ψ) =
    partialTranspose (of fun p q => ψ p * star (ψ q) : Matrix (A × (B × C)) (A × (B × C)) ℂ)
    from rfl, traceNorm_pt_pure_eq ψ horth]

/-- The three negativities of a unit vector are nonnegative. -/
theorem negativity_nonneg_three {ψ : A × B × C → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    0 ≤ negativity (pureState ψ) ∧ 0 ≤ negativity (reducedAB ψ) ∧
      0 ≤ negativity (reducedAC ψ) := by
  have h := trace_pureState_eq_one hψ
  exact ⟨negativity_nonneg h, negativity_nonneg (by rw [trace_reducedAB, h]),
    negativity_nonneg (by rw [trace_reducedAC, h])⟩

end Pure

section Iso

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype n] [DecidableEq m] in
/-- An isometry `K` (`Kᴴ K = 1`) is a contraction. -/
theorem isContraction_of_isometry {K : Matrix m n ℂ} (hK : Kᴴ * K = 1) : IsContraction K := by
  unfold IsContraction
  rw [hK, sub_self]
  exact PosSemidef.zero

/-- Conjugating by an isometry does not change the trace norm. -/
theorem traceNorm_isometry_conj {K : Matrix m n ℂ} (hK : Kᴴ * K = 1) (N : Matrix n n ℂ) :
    traceNorm (K * N * Kᴴ) = traceNorm N := by
  have h1 := isContraction_of_isometry hK
  have h2 := h1.conjTranspose
  apply le_antisymm
  · exact (traceNorm_mul_contraction_le h2 _).trans (traceNorm_contraction_mul_le h1 _)
  · have e : N = Kᴴ * (K * N * Kᴴ) * K := by
      calc N = (Kᴴ * K) * N * (Kᴴ * K) := by rw [hK, Matrix.one_mul, Matrix.mul_one]
        _ = Kᴴ * (K * N * Kᴴ) * K := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [e]
    exact (traceNorm_mul_contraction_le h1 _).trans (traceNorm_contraction_mul_le h2 _)

end Iso

section Lift

variable {A Y Y' : Type*} [Fintype A] [Fintype Y] [Fintype Y']
  [DecidableEq A] [DecidableEq Y] [DecidableEq Y']

omit [Fintype Y] [DecidableEq Y] [DecidableEq Y'] in
/-- The entries of `(1 ⊗ X) M (1 ⊗ X')`. -/
theorem one_kron_mul_mul_apply (X : Matrix Y Y' ℂ) (M : Matrix (A × Y') (A × Y') ℂ)
    (X' : Matrix Y' Y ℂ) (a a' : A) (y y' : Y) :
    (((1 : Matrix A A ℂ) ⊗ₖ X) * M * ((1 : Matrix A A ℂ) ⊗ₖ X')) (a, y) (a', y') =
      ∑ z, ∑ z', X y z * M (a, z) (a', z') * X' z' y' := by
  simp only [Matrix.mul_apply, kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_zero, Finset.sum_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  exact Finset.sum_comm

omit [Fintype Y] [DecidableEq Y] [DecidableEq Y'] in
/-- The partial transpose on the first party commutes with operators on the second party:
`((1 ⊗ X) M (1 ⊗ X'))^{T_A} = (1 ⊗ X) M^{T_A} (1 ⊗ X')`. -/
theorem partialTranspose_one_kron_conj (X : Matrix Y Y' ℂ) (M : Matrix (A × Y') (A × Y') ℂ)
    (X' : Matrix Y' Y ℂ) :
    partialTranspose (((1 : Matrix A A ℂ) ⊗ₖ X) * M * ((1 : Matrix A A ℂ) ⊗ₖ X')) =
      ((1 : Matrix A A ℂ) ⊗ₖ X) * partialTranspose M * ((1 : Matrix A A ℂ) ⊗ₖ X') := by
  ext ⟨a, y⟩ ⟨a', y'⟩
  simp only [partialTranspose, of_apply]
  rw [one_kron_mul_mul_apply, one_kron_mul_mul_apply]
  rfl

/-- Conjugating by `1 ⊗ X` for an isometry `X` on the second party does not change the
negativity. -/
theorem negativity_one_kron_conj {X : Matrix Y Y' ℂ} (hX : Xᴴ * X = 1)
    (M : Matrix (A × Y') (A × Y') ℂ) :
    negativity (((1 : Matrix A A ℂ) ⊗ₖ X) * M * ((1 : Matrix A A ℂ) ⊗ₖ X)ᴴ) = negativity M := by
  have hc : ((1 : Matrix A A ℂ) ⊗ₖ X)ᴴ = (1 : Matrix A A ℂ) ⊗ₖ Xᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_one]
  have hK : ((1 : Matrix A A ℂ) ⊗ₖ X)ᴴ * ((1 : Matrix A A ℂ) ⊗ₖ X) = 1 := by
    rw [hc, ← mul_kronecker_mul, Matrix.one_mul, hX, one_kronecker_one]
  unfold negativity
  rw [hc, partialTranspose_one_kron_conj, ← hc, traceNorm_isometry_conj hK]

end Lift

section Swap

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- The same state with `B` and `C` exchanged: `(swapBC ψ)(a, c, b) = ψ(a, b, c)`. -/
def swapBC (ψ : A × B × C → ℂ) : A × C × B → ℂ := fun x => ψ (x.1, x.2.2, x.2.1)

omit [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
/-- `ρ_AB` of the swapped state is `ρ_AC`. -/
theorem reducedAB_swapBC (ψ : A × B × C → ℂ) : reducedAB (swapBC ψ) = reducedAC ψ := rfl

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
/-- `ρ_AC` of the swapped state is `ρ_AB`. -/
theorem reducedAC_swapBC (ψ : A × B × C → ℂ) : reducedAC (swapBC ψ) = reducedAB ψ := rfl

/-- `N_A` does not change when `B` and `C` are exchanged. -/
theorem negativity_pureState_swapBC (ψ : A × B × C → ℂ) :
    negativity (pureState (swapBC ψ)) = negativity (pureState ψ) := by
  have h : partialTranspose (pureState (swapBC ψ)) = (partialTranspose (pureState ψ)).submatrix
      (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm C B))
      (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm C B)) := by
    ext ⟨a, c, b⟩ ⟨a', c', b'⟩
    rfl
  unfold negativity
  rw [h, traceNorm_submatrix_equiv]

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
/-- Exchanging `B` and `C` keeps the norm. -/
theorem sum_norm_sq_swapBC (ψ : A × B × C → ℂ) :
    ∑ x, ‖swapBC ψ x‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 :=
  Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm C B)) _ _ fun _ => rfl

end Swap

/-- `SplitsB` of the swapped state is `SplitsC`. -/
theorem splitsB_swapBC_iff {dA dB dC : ℕ} (ψ : Fin dA × Fin dB × Fin dC → ℂ) :
    SplitsB (swapBC ψ) ↔ SplitsC ψ := by
  constructor
  · rintro ⟨m, n, e, he, U, hU, Ψ₁, Ψ₂, h1, h2, h⟩
    exact ⟨m, n, e, he, U, hU, Ψ₁, Ψ₂, h1, h2, fun a b c => h a c b⟩
  · rintro ⟨m, n, e, he, U, hU, Ψ₁, Ψ₂, h1, h2, h⟩
    exact ⟨m, n, e, he, U, hU, Ψ₁, Ψ₂, h1, h2, fun a c b => h a b c⟩

section Product

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- If `(∑ s)² ≤ ∑ s²` for nonnegative `s` with `∑ s² ≠ 0`, then at most one `s i` is nonzero. -/
theorem exists_single_of_sq_sum_le {s : A → ℝ} (hs : ∀ i, 0 ≤ s i)
    (h : (∑ i, s i) ^ 2 ≤ ∑ i, s i ^ 2) (hne : ∑ i, s i ^ 2 ≠ 0) :
    ∃ k, ∀ i, i ≠ k → s i = 0 := by
  have e1 : (∑ i, s i) ^ 2 = ∑ i, (s i ^ 2 + ∑ j ∈ Finset.univ.erase i, s i * s j) := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
  rw [e1, Finset.sum_add_distrib] at h
  have h0 : ∑ i, ∑ j ∈ Finset.univ.erase i, s i * s j = 0 := le_antisymm (by linarith)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hs i) (hs j))
  have hpair : ∀ i j, i ≠ j → s i * s j = 0 := by
    intro i j hij
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hs i) (hs j)).1 h0 i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hs i) (hs j)).1 h1 j
      (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)
  obtain ⟨k, hk⟩ : ∃ k, s k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finset.sum_eq_zero fun i _ => by rw [hall i]; ring)
  exact ⟨k, fun i hi => (mul_eq_zero.1 (hpair i k hi)).resolve_right hk⟩

omit [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C] in
/-- Undoing a rotation: `rot V (rot U ψ) = ψ` when `V U = 1`. -/
theorem rot_rot {U V : Matrix A A ℂ} (h : V * U = 1) (ψ : A × B × C → ℂ) :
    rot V (rot U ψ) = ψ := by
  funext x
  simp only [rot, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ a', ∑ a, V x.1 a * (U a a' * ψ (a', x.2)) = (V * U) x.1 a' * ψ (a', x.2) := by
    intro a'
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [e, h, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

omit [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
/-- A row of norm zero vanishes. -/
theorem row_eq_zero_of_weight {ψ : A × B × C → ℂ} {i : A} (h : weight ψ i = 0) (y : B × C) :
    ψ (i, y) = 0 := by
  have h1 : ∑ y, ‖ψ (i, y)‖ ^ 2 = 0 := by rw [← weight_sq, h]; ring
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg ‖ψ (i, y)‖).1 h1 y
    (Finset.mem_univ y)
  simpa using h2

/-- **A pure state that is not a product across `A|BC` has `N_A > 0`.** After a rotation making
the rows orthogonal, `N_A = ∑_{i < j} s_i s_j`; if this vanishes, at most one row is nonzero and the
state is a product. -/
theorem negativity_pureState_pos_of_not_product {ψ : A × B × C → ℂ}
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (h : ¬ IsProductA ψ) : 0 < negativity (pureState ψ) := by
  obtain ⟨U, hU, horth⟩ := exists_rot_orthogonal ψ
  have h3 := negativity_kron_conj hU (pureState ψ)
  rw [← pureState_rot] at h3
  have hψ' : ∑ x, ‖rot U ψ x‖ ^ 2 = 1 := by rw [sum_norm_sq_rot hU]; exact hψ
  rw [← h3, negativity_pureState_of_orthogonal (rot U ψ) horth]
  by_contra hle
  have hs2 : ∑ k, weight (rot U ψ) k ^ 2 = 1 := by rw [sum_weight_sq, hψ']
  obtain ⟨k, hk⟩ := exists_single_of_sq_sum_le (weight_nonneg (rot U ψ)) (by linarith)
    (by rw [hs2]; exact one_ne_zero)
  apply h
  have hUU : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.1 hU
  refine ⟨fun a => Uᴴ a k, fun y => rot U ψ (k, y), fun a b c => ?_⟩
  have e := congrFun (rot_rot hUU ψ) (a, b, c)
  rw [← e, rot, Finset.sum_eq_single k]
  · intro i _ hi
    rw [row_eq_zero_of_weight (hk i hi), mul_zero]
  · simp

/-- A pure state with `N_A = 0` is a product across `A|BC`. -/
theorem isProductA_of_negativity_eq_zero {ψ : A × B × C → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (h : negativity (pureState ψ) = 0) : IsProductA ψ := by
  by_contra hp
  exact (negativity_pureState_pos_of_not_product hψ hp).ne' h

/-- A unit product vector across `A|BC` has `N_A = 0`: the partial transpose is the Kronecker
product of `(α αᴴ)ᵀ` and `φ φᴴ`, of trace norm `‖α‖² ‖φ‖² = 1`. -/
theorem negativity_pureState_eq_zero_of_product {ψ : A × B × C → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (h : IsProductA ψ) : negativity (pureState ψ) = 0 := by
  obtain ⟨α, φ, hαφ⟩ := h
  have hpt : partialTranspose (pureState ψ) =
      (vecMulVec α (star α))ᵀ ⊗ₖ vecMulVec φ (star φ) := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [partialTranspose, pureState, of_apply, kronecker_apply, transpose_apply,
      vecMulVec_apply, Pi.star_apply, hαφ, star_mul']
    ring
  have hprod : (∑ a, ‖α a‖ ^ 2) * (∑ y, ‖φ y‖ ^ 2) = 1 := by
    rw [← hψ, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hαφ, norm_mul, mul_pow]
  unfold negativity
  rw [hpt, traceNorm_kronecker, traceNorm_transpose, traceNorm_vecMulVec, traceNorm_vecMulVec]
  simp only [Pi.star_apply, norm_star]
  rw [Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), hprod]
  ring

end Product

end E32
