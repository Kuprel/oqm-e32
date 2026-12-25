module

public import E32.MoreBasic

/-!
# OQM E32, further claims: Lyu's Lemma 1 (row dominance) and the copositivity of `M`

Lyu (arXiv:2611.40361v2), Lemma 1: for `ψ = ∑_{i<r} s_i |i⟩_A |w_i⟩_BC` in Schmidt form,
`0 ≤ P ≤ I`, `0 ≤ Q ≤ I` and `p, q ≥ 0` with `p² + q² ≤ 1`, the matrix
`M_ii = ⟨w_i|Z_ii|w_i⟩`, `M_ij = 1/2 + Re⟨w_j|Z_ij|w_i⟩` satisfies `M_ii + ∑_{j ∈ S} M_ij ≥ 0` for
every row `i` and every set `S` of other indices (`rowDominance`); with `M_ij = M_ji` this makes
`M` copositive (`rowMatrixCopositive`). With `pq ≤ κp, κq` for `κ = max(p, q)` the same steps give
`tᵀ M t ≥ (1 - κ) ∑_i t_i² M_ii` (Lyu, "Equality"; `sharpenedCopositivity`).

The link to `E32/Blocks.lean`: with `V` the isometry with columns `u_i`, the blocks of `P` in the
Schmidt basis are the blocks `blk P' i j` of the effect `P' = (V ⊗ I)ᴴ P (V ⊗ I)` on `Fin r × B`
(`schmidtOp`, `isEffect_schmidtOp`), and `⟨w_j|P_ij ⊗ I|w_i⟩ = Tr(F_jᴴ P_ij F_i)`,
`⟨w_j|I ⊗ Q_ij|w_i⟩ = Tr(F_jᴴ F_i Q_ijᵀ)` for the matrices `F_i(b, c) = w_i(b, c)`
(`dotProduct_kron_one`, `dotProduct_one_kron`). The row bound of `E32/Blocks.lean` then gives the
paper's steps (a)-(c): `M_ij ≥ -b_j` and `∑_{j ≠ i} b_j ≤ κ M_ii` (`row_dominance_sharp`).
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E32

section Rotate

variable {A X : Type*} [Fintype A] [Fintype X] [DecidableEq A] [DecidableEq X] {r : ℕ}

/-- The operator on `Fin r × X` whose blocks are the blocks `⟨i|_A P |j⟩_A` of `P` in the basis
`u` (the Schmidt basis). -/
def schmidtOp (u : Fin r → A → ℂ) (P : Matrix (A × X) (A × X) ℂ) :
    Matrix (Fin r × X) (Fin r × X) ℂ :=
  Matrix.of fun x y => schmidtBlock u P x.1 y.1 x.2 y.2

omit [Fintype X] [DecidableEq A] [DecidableEq X] in
/-- The blocks of `schmidtOp u P` are the Schmidt blocks of `P`. -/
theorem blk_schmidtOp (u : Fin r → A → ℂ) (P : Matrix (A × X) (A × X) ℂ) (i j : Fin r) :
    blk (schmidtOp u P) i j = schmidtBlock u P i j := by
  ext x x'
  rfl

/-- The isometry `V ⊗ I` from `Fin r × X` to `A × X`, with `V` the matrix with columns `u_i`. -/
def isoOp (u : Fin r → A → ℂ) : Matrix (A × X) (Fin r × X) ℂ :=
  (Matrix.of fun a i => u i a) ⊗ₖ (1 : Matrix X X ℂ)

omit [DecidableEq A] in
/-- `schmidtOp u P = (V ⊗ I)ᴴ P (V ⊗ I)`. -/
theorem schmidtOp_eq (u : Fin r → A → ℂ) (P : Matrix (A × X) (A × X) ℂ) :
    schmidtOp u P = (isoOp (X := X) u)ᴴ * P * isoOp (X := X) u := by
  ext ⟨i, x⟩ ⟨j, x'⟩
  simp only [schmidtOp, schmidtBlock, of_apply, Matrix.mul_apply, isoOp, conjTranspose_apply,
    kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [mul_ite, mul_one, mul_zero, apply_ite (star : ℂ → ℂ), star_zero, ite_mul, zero_mul,
    Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_comm

omit [DecidableEq A] in
/-- For orthonormal `u_i`, `V ⊗ I` is an isometry. -/
theorem isoOp_isometry {u : Fin r → A → ℂ}
    (hu : ∀ i j, ∑ a, star (u i a) * u j a = if i = j then 1 else 0) :
    (isoOp (X := X) u)ᴴ * isoOp (X := X) u = 1 := by
  have hV : (Matrix.of fun a i => u i a)ᴴ * (Matrix.of fun a i => u i a) = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hu i j
  rw [isoOp, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hV, Matrix.one_mul,
    one_kronecker_one]

/-- The Schmidt-basis operator of an effect is an effect. -/
theorem isEffect_schmidtOp {u : Fin r → A → ℂ}
    (hu : ∀ i j, ∑ a, star (u i a) * u j a = if i = j then 1 else 0)
    {P : Matrix (A × X) (A × X) ℂ} (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef) :
    (schmidtOp u P).PosSemidef ∧ (1 - schmidtOp u P).PosSemidef := by
  rw [schmidtOp_eq]
  refine ⟨hP.conjTranspose_mul_mul_same _, ?_⟩
  have h : 1 - (isoOp (X := X) u)ᴴ * P * isoOp (X := X) u =
      (isoOp (X := X) u)ᴴ * (1 - P) * isoOp (X := X) u := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, isoOp_isometry hu]
  rw [h]
  exact hP1.conjTranspose_mul_mul_same _

end Rotate

section Vectors

variable {B C : Type*} [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]

/-- A vector on `B × C` as a matrix on `B × C`. -/
def toMat (v : B × C → ℂ) : Matrix B C ℂ := Matrix.of fun b c => v (b, c)

omit [DecidableEq B] in
/-- `⟨w|Y ⊗ I|v⟩ = Tr(Fwᴴ Y Fv)`. -/
theorem dotProduct_kron_one (Y : Matrix B B ℂ) (v w : B × C → ℂ) :
    star w ⬝ᵥ ((Y ⊗ₖ (1 : Matrix C C ℂ)) *ᵥ v) = ((toMat w)ᴴ * (Y * toMat v)).trace := by
  simp only [dotProduct, mulVec, Matrix.trace, diag_apply, Matrix.mul_apply, kronecker_apply,
    Matrix.one_apply, Fintype.sum_prod_type, toMat, of_apply, conjTranspose_apply, Pi.star_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  exact Finset.sum_comm

omit [DecidableEq C] in
/-- `⟨w|I ⊗ Y|v⟩ = Tr(Fwᴴ Fv Yᵀ)`. -/
theorem dotProduct_one_kron (Y : Matrix C C ℂ) (v w : B × C → ℂ) :
    star w ⬝ᵥ (((1 : Matrix B B ℂ) ⊗ₖ Y) *ᵥ v) = ((toMat w)ᴴ * (toMat v * Yᵀ)).trace := by
  simp only [dotProduct, mulVec, Matrix.trace, diag_apply, Matrix.mul_apply, kronecker_apply,
    Matrix.one_apply, Fintype.sum_prod_type, toMat, of_apply, conjTranspose_apply, Pi.star_apply,
    transpose_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c' _ => by ring

omit [DecidableEq B] [DecidableEq C] in
/-- A unit vector gives a matrix of Hilbert-Schmidt norm one. -/
theorem ip_toMat_self {v : B × C → ℂ} (hv : ∑ y, star (v y) * v y = 1) :
    ip (toMat v) (toMat v) = 1 := by
  rw [ip_self_eq_sum]
  have h : ∑ y, star (v y) * v y = ((∑ y, ‖v y‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  rw [h] at hv
  have hv' : ∑ y, ‖v y‖ ^ 2 = 1 := by exact_mod_cast hv
  rw [← hv', Fintype.sum_prod_type]
  rfl

end Vectors

section Core

variable {R B C : Type*} [Fintype R] [Fintype B] [Fintype C]
  [DecidableEq R] [DecidableEq B] [DecidableEq C]

/-- **Row dominance, in the block form** (Lyu's proof of Lemma 1, steps (a)-(c), with the
sharpening of "Equality"). For effects `P`, `Q`, weights `p, q ≥ 0` with `p² + q² ≤ 1`, matrices
`F_i` of norm one, and `M_ii = Re⟨F_i, Z_ii F_i⟩`, `M_ij = 1/2 + Re⟨F_j, Z_ij F_i⟩` with
`Z_ij F = p P_ij F + q F Q_ijᵀ`, every row satisfies `M_ii + ∑_{j ∈ S} M_ij ≥ (1 - κ) M_ii` for
`i ∉ S`, whenever `pq ≤ κp` and `pq ≤ κq`. -/
theorem row_dominance_sharp {P : Matrix (R × B) (R × B) ℂ} {Q : Matrix (R × C) (R × C) ℂ}
    (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef) (hQ : Q.PosSemidef) (hQ1 : (1 - Q).PosSemidef)
    {p q κ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ^ 2 + q ^ 2 ≤ 1) (h5 : p * q ≤ κ * p)
    (h6 : p * q ≤ κ * q) (F : R → Matrix B C ℂ) (hF : ∀ i, ip (F i) (F i) = 1) (M : R → R → ℝ)
    (hMii : ∀ i, M i i = ip (F i) (p • (blk P i i * F i) + q • (F i * (blk Q i i)ᵀ)))
    (hMij : ∀ i j, i ≠ j →
      M i j = 1 / 2 + ip (F j) (p • (blk P i j * F i) + q • (F i * (blk Q i j)ᵀ)))
    (i : R) (S : Finset R) (hS : i ∉ S) : (1 - κ) * M i i ≤ M i i + ∑ j ∈ S, M i j := by
  set b : R → ℝ := fun j => p * q * (ip (blk P j i * F i) (blk P j i * F i) +
    ip (F i * (blk Q j i)ᵀ) (F i * (blk Q j i)ᵀ)) with hbdef
  have hb : ∀ j, 0 ≤ b j := fun j =>
    mul_nonneg (mul_nonneg hp hq) (add_nonneg (ip_self_nonneg _) (ip_self_nonneg _))
  -- (b), (c): `M_ij ≥ -b_j` from the row bound and Cauchy-Schwarz
  have hoff : ∀ j, j ≠ i → -b j ≤ M i j := by
    intro j hji
    have hrow := row_bound hP hP1 hQ hQ1 hp hq hpq (Ne.symm hji) (F i)
    have hcs := ip_sq_le (F j) (p • (blk P i j * F i) + q • (F i * (blk Q i j)ᵀ))
    rw [hF i] at hrow
    rw [hF j, one_mul] at hcs
    set T := ip (F j) (p • (blk P i j * F i) + q • (F i * (blk Q i j)ᵀ))
    have h1 : T ^ 2 ≤ (1 / 2 + b j) ^ 2 := by
      have : T ^ 2 ≤ 1 / 4 + b j := hcs.trans (by simpa [hbdef] using hrow)
      nlinarith [hb j]
    have h2 := (abs_le_of_sq_le_sq' h1 (by linarith [hb j])).1
    rw [hMij i j (Ne.symm hji)]
    linarith
  -- (a), (c): `∑_{j ≠ i} b_j ≤ κ M_ii`
  have hdiag : ∑ j ∈ Finset.univ.erase i, b j ≤ κ * M i i := by
    have h1 := sum_erase_blk_le hP hP1 i (F i)
    have h2 := sum_erase_blk_right_le hQ hQ1 i (F i)
    have h3 : 0 ≤ ip (F i) (blk P i i * F i) :=
      le_trans (Finset.sum_nonneg fun _ _ => ip_self_nonneg _) h1
    have h4 : 0 ≤ ip (F i) (F i * (blk Q i i)ᵀ) :=
      le_trans (Finset.sum_nonneg fun _ _ => ip_self_nonneg _) h2
    rw [hMii i, ip_add_right, ip_smul_right, ip_smul_right]
    calc ∑ j ∈ Finset.univ.erase i, b j
        = p * q * (∑ j ∈ Finset.univ.erase i, ip (blk P j i * F i) (blk P j i * F i) +
            ∑ j ∈ Finset.univ.erase i, ip (F i * (blk Q j i)ᵀ) (F i * (blk Q j i)ᵀ)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ p * q * (ip (F i) (blk P i i * F i) + ip (F i) (F i * (blk Q i i)ᵀ)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_nonneg hp hq)
      _ ≤ κ * (p * ip (F i) (blk P i i * F i) + q * ip (F i) (F i * (blk Q i i)ᵀ)) := by
          rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc]
          exact add_le_add (mul_le_mul_of_nonneg_right h5 h3) (mul_le_mul_of_nonneg_right h6 h4)
  -- the row
  have hsub : S ⊆ Finset.univ.erase i := fun j hj =>
    Finset.mem_erase.2 ⟨fun h => hS (h ▸ hj), Finset.mem_univ j⟩
  have h1 : ∑ j ∈ S, b j ≤ ∑ j ∈ Finset.univ.erase i, b j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hb j
  have h2 : -∑ j ∈ S, b j ≤ ∑ j ∈ S, M i j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j hj => hoff j (fun h => hS (h ▸ hj))
  linarith

/-- **Row dominance, in the block form** (Lyu's proof of Lemma 1, steps (a)-(c)): the case `κ = 1`
of `row_dominance_sharp`, `M_ii + ∑_{j ∈ S} M_ij ≥ 0` for `i ∉ S`. -/
theorem row_dominance_core {P : Matrix (R × B) (R × B) ℂ} {Q : Matrix (R × C) (R × C) ℂ}
    (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef) (hQ : Q.PosSemidef) (hQ1 : (1 - Q).PosSemidef)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ^ 2 + q ^ 2 ≤ 1)
    (F : R → Matrix B C ℂ) (hF : ∀ i, ip (F i) (F i) = 1) (M : R → R → ℝ)
    (hMii : ∀ i, M i i = ip (F i) (p • (blk P i i * F i) + q • (F i * (blk Q i i)ᵀ)))
    (hMij : ∀ i j, i ≠ j →
      M i j = 1 / 2 + ip (F j) (p • (blk P i j * F i) + q • (F i * (blk Q i j)ᵀ)))
    (i : R) (S : Finset R) (hS : i ∉ S) : 0 ≤ M i i + ∑ j ∈ S, M i j := by
  have hp1 : p ≤ 1 := by nlinarith [sq_nonneg q]
  have hq1 : q ≤ 1 := by nlinarith [sq_nonneg p]
  have h := row_dominance_sharp hP hP1 hQ hQ1 hp hq hpq (κ := 1)
    (by rw [one_mul]; exact mul_le_of_le_one_right hp hq1)
    (by rw [one_mul]; exact mul_le_of_le_one_left hq hp1) F hF M hMii hMij i S hS
  linarith

/-- **Row dominance implies copositivity** (Lyu, proof of Theorem 1), with a lower bound: a
symmetric matrix whose rows satisfy `M_ii + ∑_{j ∈ S} M_ij ≥ c_i` for all `S ∌ i` has
`tᵀ M t ≥ ∑_i t_i² c_i` for `t ≥ 0`. -/
theorem copositive_bound_of_row_dominance {M : R → R → ℝ} (hsymm : ∀ i j, M i j = M j i)
    (c : R → ℝ) (hrow : ∀ i (S : Finset R), i ∉ S → c i ≤ M i i + ∑ j ∈ S, M i j) (t : R → ℝ)
    (ht : ∀ i, 0 ≤ t i) : ∑ i, t i ^ 2 * c i ≤ ∑ i, ∑ j, t i * M i j * t j := by
  set m : R → R → ℝ := fun i j => min (M i j) 0 with hmdef
  -- dropping the nonnegative off-diagonal terms, and `t_i t_j ≤ (t_i² + t_j²)/2`
  have hpair : ∀ i j, (t i ^ 2 + t j ^ 2) / 2 * m i j ≤ t i * M i j * t j := by
    intro i j
    have hti := ht i
    have htj := ht j
    rcases le_total 0 (M i j) with h | h
    · rw [hmdef]
      simp only [min_eq_right h, mul_zero]
      positivity
    · rw [hmdef]
      simp only [min_eq_left h]
      nlinarith [sq_nonneg (t i - t j)]
  have e1 : ∑ i, ∑ j, t i * M i j * t j =
      ∑ i, (t i * M i i * t i + ∑ j ∈ Finset.univ.erase i, t i * M i j * t j) :=
    Finset.sum_congr rfl fun i _ => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have e2 : ∑ i, ∑ j ∈ Finset.univ.erase i, t j ^ 2 / 2 * m i j =
      ∑ i, ∑ j ∈ Finset.univ.erase i, t i ^ 2 / 2 * m i j := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.univ.erase j)
      (by simp [ne_comm])]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [hmdef, hsymm i j]
  have h1 : ∑ i, ∑ j ∈ Finset.univ.erase i, t i ^ 2 * m i j ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, t i * M i j * t j := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i) => hpair i j
    have e3 : ∀ i j, (t i ^ 2 + t j ^ 2) / 2 * m i j = t i ^ 2 / 2 * m i j + t j ^ 2 / 2 * m i j :=
      fun i j => by ring
    simp only [e3, Finset.sum_add_distrib, e2] at h
    have e4 : ∀ i j, t i ^ 2 * m i j = t i ^ 2 / 2 * m i j + t i ^ 2 / 2 * m i j := fun i j => by
      ring
    simp only [e4, Finset.sum_add_distrib]
    exact h
  -- each row is a row-dominance sum over `S_i = {j ≠ i | M_ij < 0}`
  have h2 : ∀ i, t i ^ 2 * c i ≤ t i ^ 2 * (M i i + ∑ j ∈ Finset.univ.erase i, m i j) := by
    intro i
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have e5 : ∑ j ∈ Finset.univ.erase i, m i j =
        ∑ j ∈ (Finset.univ.erase i).filter (fun j => M i j < 0), M i j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hmdef]
      by_cases h : M i j < 0
      · simp only [min_eq_left h.le, h, ite_true]
      · simp only [min_eq_right (not_lt.1 h), h, ite_false]
    rw [e5]
    exact hrow i _ (by simp)
  rw [e1]
  have h3 : ∑ i, t i ^ 2 * (M i i + ∑ j ∈ Finset.univ.erase i, m i j) =
      ∑ i, t i * M i i * t i + ∑ i, ∑ j ∈ Finset.univ.erase i, t i ^ 2 * m i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_add, Finset.mul_sum]; ring
  have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  rw [Finset.sum_add_distrib]
  linarith

/-- **Row dominance implies copositivity** (Lyu, proof of Theorem 1): a symmetric matrix whose
rows satisfy `M_ii + ∑_{j ∈ S} M_ij ≥ 0` for all `S ∌ i` has `tᵀ M t ≥ 0` for `t ≥ 0`. -/
theorem copositive_of_row_dominance {M : R → R → ℝ} (hsymm : ∀ i j, M i j = M j i)
    (hrow : ∀ i (S : Finset R), i ∉ S → 0 ≤ M i i + ∑ j ∈ S, M i j) (t : R → ℝ)
    (ht : ∀ i, 0 ≤ t i) : 0 ≤ ∑ i, ∑ j, t i * M i j * t j := by
  have h := copositive_bound_of_row_dominance hsymm (fun _ => 0) hrow t ht
  simpa using h

end Core

section Paper

variable {dA dB dC r : ℕ}

/-- `M` in the block form: `M_ij = [i ≠ j]/2 + Re⟨F_j, Z_ij F_i⟩`. -/
theorem rowMatrix_eq {u : Fin r → Fin dA → ℂ} {w : Fin r → Fin dB × Fin dC → ℂ}
    {P : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    {Q : Matrix (Fin dA × Fin dC) (Fin dA × Fin dC) ℂ} (p q : ℝ) (i j : Fin r) :
    rowMatrix p q u w P Q i j = (if i = j then 0 else 1 / 2) +
      ip (toMat (w j)) (p • (blk (schmidtOp u P) i j * toMat (w i)) +
        q • (toMat (w i) * (blk (schmidtOp u Q) i j)ᵀ)) := by
  have h : (star (w j) ⬝ᵥ (blockZ p q u P Q i j *ᵥ w i)).re =
      ip (toMat (w j)) (p • (blk (schmidtOp u P) i j * toMat (w i)) +
        q • (toMat (w i) * (blk (schmidtOp u Q) i j)ᵀ)) := by
    rw [blockZ, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, dotProduct_kron_one, dotProduct_one_kron, blk_schmidtOp, blk_schmidtOp,
      ip_add_right, ip_smul_right, ip_smul_right, ip, ip]
    simp only [smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
  by_cases hij : i = j
  · subst hij
    rw [rowMatrix, ite_eq_left rfl, ite_eq_left rfl, h, zero_add]
  · rw [rowMatrix, ite_eq_right hij, ite_eq_right hij, h]

/-- `M` is symmetric. -/
theorem rowMatrix_symm {u : Fin r → Fin dA → ℂ} {w : Fin r → Fin dB × Fin dC → ℂ}
    {P : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    {Q : Matrix (Fin dA × Fin dC) (Fin dA × Fin dC) ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (p q : ℝ) (i j : Fin r) : rowMatrix p q u w P Q i j = rowMatrix p q u w P Q j i := by
  have hP' : (schmidtOp u P).IsHermitian := by
    rw [schmidtOp_eq]
    exact (hP.conjTranspose_mul_mul_same _).isHermitian
  have hQ' : (schmidtOp u Q).IsHermitian := by
    rw [schmidtOp_eq]
    exact (hQ.conjTranspose_mul_mul_same _).isHermitian
  rw [rowMatrix_eq, rowMatrix_eq]
  congr 1
  · by_cases hij : i = j
    · rw [hij]
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
  · rw [ip_add_right, ip_add_right, ip_smul_right, ip_smul_right, ip_smul_right, ip_smul_right,
      ip_blk_symm hP' i j, ip_blk_right_symm hQ' i j]

/-- **Lemma 1 (row dominance)** (Lyu, arXiv:2611.40361v2): `M_ii + ∑_{j ∈ S} M_ij ≥ 0`. -/
theorem rowDominance : RowDominance := by
  rintro dA dB dC r ψ s u w ⟨-, hu, hw, -⟩ P Q hP hP1 hQ hQ1 p q hp hq hpq i S hS
  obtain ⟨hP', hP1'⟩ := isEffect_schmidtOp (X := Fin dB) hu hP hP1
  obtain ⟨hQ', hQ1'⟩ := isEffect_schmidtOp (X := Fin dC) hu hQ hQ1
  exact row_dominance_core hP' hP1' hQ' hQ1' hp hq hpq (fun i => toMat (w i))
    (fun i => ip_toMat_self ((hw i i).trans (ite_eq_left rfl))) (rowMatrix p q u w P Q)
    (fun i => by rw [rowMatrix_eq, ite_eq_left rfl, zero_add])
    (fun i j hij => by rw [rowMatrix_eq, ite_eq_right hij]) i S hS

/-- **`M` is copositive** (Lyu, proof of Theorem 1): `M` is symmetric and `tᵀ M t ≥ 0` for every
`t ≥ 0`. -/
theorem rowMatrixCopositive : RowMatrixCopositive := by
  intro dA dB dC r ψ s u w hform P Q hP hP1 hQ hQ1 p q hp hq hpq
  have hsymm := rowMatrix_symm (u := u) (w := w) hP hQ p q
  have hrow := rowDominance dA dB dC r ψ s u w hform P Q hP hP1 hQ hQ1 p q hp hq hpq
  refine ⟨hsymm, fun i => ?_, fun t ht => copositive_of_row_dominance hsymm hrow t ht⟩
  simpa using hrow i ∅ (Finset.notMem_empty i)

/-- **The sharpened bound** (Lyu, "Equality"): `tᵀ M t ≥ (1 - κ) ∑_i t_i² M_ii` for `t ≥ 0`, with
`κ = max(p, q)`. -/
theorem sharpenedCopositivity : SharpenedCopositivity := by
  rintro dA dB dC r ψ s u w ⟨-, hu, hw, -⟩ P Q hP hP1 hQ hQ1 p q hp hq hpq t ht
  obtain ⟨hP', hP1'⟩ := isEffect_schmidtOp (X := Fin dB) hu hP hP1
  obtain ⟨hQ', hQ1'⟩ := isEffect_schmidtOp (X := Fin dC) hu hQ hQ1
  have hrow := row_dominance_sharp hP' hP1' hQ' hQ1' hp hq hpq (κ := max p q)
    (by rw [mul_comm (max p q)]; exact mul_le_mul_of_nonneg_left (le_max_right p q) hp)
    (by rw [mul_comm p q, mul_comm (max p q)]; exact mul_le_mul_of_nonneg_left (le_max_left p q) hq)
    (fun i => toMat (w i)) (fun i => ip_toMat_self ((hw i i).trans (ite_eq_left rfl)))
    (rowMatrix p q u w P Q) (fun i => by rw [rowMatrix_eq, ite_eq_left rfl, zero_add])
    (fun i j hij => by rw [rowMatrix_eq, ite_eq_right hij])
  have h := copositive_bound_of_row_dominance (rowMatrix_symm (u := u) (w := w) hP hQ p q)
    (fun i => (1 - max p q) * rowMatrix p q u w P Q i i) hrow t ht
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
  ring

end Paper

end E32
