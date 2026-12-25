module

public import E32.Blocks

/-!
# OQM E32, further claims: when the row dominance bound is tight

The core inequality of `E32/Blocks.lean` (Lyu's row dominance and copositivity, written for the
rows `F_i` of the state) is
`0 ≤ ½ ∑_{i≠j} s_i s_j + p ∑_{i,j} ⟨F_j, P_ij F_i⟩ + q ∑_{i,j} ⟨F_j, F_i Q_ijᵀ⟩`.
This file analyses the case where the right side is `≤ 0`, for the paragraph "Equality" of
Lyu (arXiv:2611.40361v2, after the proof of Theorem 1). For one vanishing share the paper cites
the disentangling theorem of He and Vidal; here that case is proved directly (`tight_q0`).

* `q = 0` (`tight_q0`): every term of the row decomposition vanishes. The diagonal terms give
  `P_ki F_i = 0` for all `k`, the off-diagonal ones are equality cases of the Cauchy-Schwarz
  inequality, `s_i F_j = -2 s_j P_ij F_i`, and equality in the block bound `‖P_ij F‖ ≤ ‖F‖/2` gives
  `P_ji P_ij F_i = F_i/4`. Together: `F_jᴴ F_i = 0` for `i ≠ j` and
  `s_j² F_iᴴ F_i = s_i² F_jᴴ F_j`. This is the case where `A` shares its negativity with `B` alone.
* `p, q > 0` with `p² + q² = 1` (`tight_pq`): the sharpened row bound
  `∑_i (p(1-q) ⟨F_i, P_ii F_i⟩ + q(1-p) ⟨F_i, F_i Q_iiᵀ⟩) ≤ right side` (Lyu: "Using `pq ≤ κp, κq`
  in step (c) sharpens the proof") forces all diagonal terms to vanish. Then two rows `i ≠ j` of
  positive norm are impossible: with `U = P_ij` on the left and `V = Q_ij` on the right, Lyu's
  relations `U F_j = 0`, `F_i V_jiᵀ = 0`, `F_i Vᵀ V_jiᵀ = F_i/4` and
  `s_i F_j = -2 s_j (p U F_i + q F_i Vᵀ)` give `(q/4) U F_i = 0`, against `‖U F_i‖ = s_i/2`.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace E32

section HS

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A matrix with `⟨F, F⟩ = 0` is zero. -/
theorem eq_zero_of_ip_self {F : Matrix m n ℂ} (h : ip F F = 0) : F = 0 := by
  rw [ip_self_eq_sum] at h
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
    sq_nonneg ‖F i j‖)).1 h i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖F i j‖)).1 h1 j
    (Finset.mem_univ _)
  simpa using h2

/-- Equality in the Cauchy-Schwarz inequality: if `‖G‖ = t`, `‖Z‖ ≤ s/2` and
`⟨G, Z⟩ = -s t/2`, then `s G = -2 t Z`. -/
theorem smul_eq_of_ip_eq {G Z : Matrix m n ℂ} {s t : ℝ} (hG : ip G G = t ^ 2)
    (hZ : ip Z Z ≤ s ^ 2 / 4) (hGZ : ip G Z = -(s * t) / 2) : s • G = (-2 * t) • Z := by
  have h := ip_self_comb s (2 * t) G Z
  have h4 := mul_le_mul_of_nonneg_left hZ (sq_nonneg (2 * t))
  have h0 : ip (s • G + (2 * t) • Z) (s • G + (2 * t) • Z) ≤ 0 := by
    rw [h, hG, hGZ]
    nlinarith
  have h5 := eq_zero_of_ip_self (le_antisymm h0 (ip_self_nonneg _))
  rw [add_eq_zero_iff_eq_neg] at h5
  rw [h5, ← neg_smul]
  ring_nf

/-- The norm of a real multiple. -/
theorem ip_smul_smul (r : ℝ) (F : Matrix m n ℂ) : ip (r • F) (r • F) = r ^ 2 * ip F F := by
  rw [ip_smul_left, ip_smul_right]
  ring

end HS

section Decomp

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The row decomposition of the quadratic form:
`½((∑ s)² - ∑ s²) + ∑_{i,j} T_ij = ∑_i (T_ii + ∑_{j ≠ i} (T_ij + s_i s_j / 2))`. -/
theorem row_decomp (T : A → A → ℝ) (s : A → ℝ) :
    ((∑ i, s i) ^ 2 - ∑ i, s i ^ 2) / 2 + ∑ i, ∑ j, T i j =
      ∑ i, (T i i + ∑ j ∈ Finset.univ.erase i, (T i j + s i * s j / 2)) := by
  have e1 : (∑ i, s i) ^ 2 = ∑ i, (s i ^ 2 + ∑ j ∈ Finset.univ.erase i, s i * s j) := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
  have e2 : ∑ i, ∑ j, T i j = ∑ i, (T i i + ∑ j ∈ Finset.univ.erase i, T i j) :=
    Finset.sum_congr rfl fun i _ => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [e1, e2]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div]
  ring

/-- Row dominance with slack: if `T_ij + s_i s_j/2 ≥ -(β_ij + β_ji)/2` off the diagonal and
`∑_{j ≠ i} β_ij + σ_i ≤ T_ii`, then `∑ σ_i ≤ ½((∑ s)² - ∑ s²) + ∑_{i,j} T_ij`. -/
theorem slack_of_row_dominance {T β : A → A → ℝ} {s σ : A → ℝ}
    (hoff : ∀ i j, i ≠ j → -((β i j + β j i) / 2) ≤ T i j + s i * s j / 2)
    (hdiag : ∀ i, ∑ j ∈ Finset.univ.erase i, β i j + σ i ≤ T i i) :
    ∑ i, σ i ≤ ((∑ i, s i) ^ 2 - ∑ i, s i ^ 2) / 2 + ∑ i, ∑ j, T i j := by
  rw [row_decomp]
  have e3 : ∑ i, ∑ j ∈ Finset.univ.erase i, β j i = ∑ i, ∑ j ∈ Finset.univ.erase i, β i j :=
    Finset.sum_comm' (by simp [ne_comm])
  have h1 : ∑ i, ∑ j ∈ Finset.univ.erase i, (-((β i j + β j i) / 2)) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, (T i j + s i * s j / 2) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
      hoff i j (Finset.ne_of_mem_erase hj).symm
  have h2 : ∑ i, (∑ j ∈ Finset.univ.erase i, β i j + σ i) ≤ ∑ i, T i i :=
    Finset.sum_le_sum fun i _ => hdiag i
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div] at *
  linarith

/-- If a sum of nonnegative terms `X_i + ∑_{j ≠ i} Y_ij` is `≤ 0`, every term vanishes. -/
theorem terms_eq_zero {X : A → ℝ} {Y : A → A → ℝ} (hX : ∀ i, 0 ≤ X i)
    (hY : ∀ i j, i ≠ j → 0 ≤ Y i j)
    (h : ∑ i, (X i + ∑ j ∈ Finset.univ.erase i, Y i j) ≤ 0) :
    (∀ i, X i = 0) ∧ ∀ i j, i ≠ j → Y i j = 0 := by
  have hY' : ∀ i, 0 ≤ ∑ j ∈ Finset.univ.erase i, Y i j := fun i =>
    Finset.sum_nonneg fun j hj => hY i j (Finset.ne_of_mem_erase hj).symm
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => add_nonneg (hX i) (hY' i)).1
    (le_antisymm h (Finset.sum_nonneg fun i _ => add_nonneg (hX i) (hY' i)))
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have := hall i (Finset.mem_univ i)
    linarith [hY' i, hX i]
  · have h1 := hall i (Finset.mem_univ i)
    have h2 : ∑ j ∈ Finset.univ.erase i, Y i j = 0 := by linarith [hX i, hY' i]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j hj => hY i j
      (Finset.ne_of_mem_erase hj).symm).1 h2 j (Finset.mem_erase.2 ⟨Ne.symm hij,
        Finset.mem_univ j⟩)

end Decomp

section Eigen

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B]

/-- **Equality in the block bound**: if `‖P_ij G‖² = ‖G‖²/4` for an effect `P` and `i ≠ j`, then
`P_ji P_ij G = G/4`. -/
theorem blk_eigen {P : Matrix (A × B) (A × B) ℂ} (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef)
    {i j : A} (hij : i ≠ j) (G : Matrix B C ℂ)
    (h : ip (blk P i j * G) (blk P i j * G) = ip G G / 4) :
    blk P j i * (blk P i j * G) = (1 / 4 : ℝ) • G := by
  set X := blk P j i * (blk P i j * G)
  have h1 : ip X X ≤ ip G G / 16 := by
    have := blk_le_quarter hP hP1 (Ne.symm hij) (blk P i j * G)
    rw [h] at this
    linarith
  have h2 : ip X G = ip G G / 4 := by
    rw [ip_comm, ip_blk_symm hP.isHermitian j i, h]
  have h3 := ip_self_comb 1 (-(1 / 4)) X G
  have h4 : ip ((1 : ℝ) • X + (-(1 / 4) : ℝ) • G) ((1 : ℝ) • X + (-(1 / 4) : ℝ) • G) ≤ 0 := by
    rw [h3, h2]
    nlinarith
  have h5 := eq_zero_of_ip_self (le_antisymm h4 (ip_self_nonneg _))
  rw [one_smul, add_eq_zero_iff_eq_neg, ← neg_smul, neg_neg] at h5
  exact h5

omit [DecidableEq B] in
/-- Equality in the block bound for the right action: if `‖G Q_ijᵀ‖² = ‖G‖²/4`, then
`G Q_ijᵀ Q_jiᵀ = G/4`. -/
theorem blk_right_eigen [DecidableEq C] {Q : Matrix (A × C) (A × C) ℂ} (hQ : Q.PosSemidef)
    (hQ1 : (1 - Q).PosSemidef) {i j : A} (hij : i ≠ j) (G : Matrix B C ℂ)
    (h : ip (G * (blk Q i j)ᵀ) (G * (blk Q i j)ᵀ) = ip G G / 4) :
    G * (blk Q i j)ᵀ * (blk Q j i)ᵀ = (1 / 4 : ℝ) • G := by
  have h' : ip (blk Q i j * Gᵀ) (blk Q i j * Gᵀ) = ip Gᵀ Gᵀ / 4 := by
    rw [blk_mul_transpose, ip_transpose, ip_transpose, h]
  have e := congrArg transpose (blk_eigen hQ hQ1 hij Gᵀ h')
  rw [transpose_smul, transpose_transpose, transpose_mul, blk_mul_transpose,
    transpose_transpose] at e
  exact e

end Eigen

section Tight

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Fintype C] [DecidableEq B] [DecidableEq C] in
/-- `(r • X)ᴴ * (r • Y) = r² • (Xᴴ * Y)` for real `r`. -/
theorem smul_conjTranspose_mul_smul (r : ℝ) (X Y : Matrix B C ℂ) :
    (r • X)ᴴ * (r • Y) = (r ^ 2) • (Xᴴ * Y) := by
  rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

omit [DecidableEq C] in
/-- **The tight case with `q = 0`.** If
`½((∑ s)² - ∑ s²) + ∑_{i,j} ⟨F_j, P_ij F_i⟩ ≤ 0` for an effect `P` and rows `F_i` of norms `s_i`,
then `F_jᴴ F_i = 0` for `i ≠ j` and `s_j² F_iᴴ F_i = s_i² F_jᴴ F_j` for all `i, j`. -/
theorem tight_q0 {P : Matrix (A × B) (A × B) ℂ} (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef)
    (F : A → Matrix B C ℂ) (s : A → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hF : ∀ i, ip (F i) (F i) = s i ^ 2)
    (hE : ((∑ i, s i) ^ 2 - ∑ i, s i ^ 2) / 2 + ∑ i, ∑ j, ip (F j) (blk P i j * F i) ≤ 0) :
    (∀ i j, i ≠ j → (F j)ᴴ * F i = 0) ∧
      ∀ i j, (s j ^ 2) • ((F i)ᴴ * F i) = (s i ^ 2) • ((F j)ᴴ * F j) := by
  set T : A → A → ℝ := fun i j => ip (F j) (blk P i j * F i) with hTdef
  have hD : ∀ i, ∑ k, ip (blk P k i * F i) (blk P k i * F i) ≤ T i i := fun i =>
    sum_blk_le hP hP1 i (F i)
  have hDnn : ∀ i, 0 ≤ T i i := fun i =>
    le_trans (Finset.sum_nonneg fun _ _ => ip_self_nonneg _) (hD i)
  have hoff : ∀ i j, i ≠ j → 0 ≤ T i j + s i * s j / 2 := by
    intro i j hij
    have h1 := ip_sq_le (F j) (blk P i j * F i)
    have h2 := blk_le_quarter hP hP1 hij (F i)
    rw [hF] at h1 h2
    have h3 : T i j ^ 2 ≤ (s i * s j / 2) ^ 2 := by
      refine h1.trans ?_
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg (s j))
      nlinarith
    have h4 := abs_le_of_sq_le_sq' h3 (by have := hs i; have := hs j; positivity)
    linarith [h4.1]
  rw [row_decomp] at hE
  obtain ⟨hdiag0, hoff0⟩ := terms_eq_zero hDnn hoff hE
  -- the diagonal terms vanish: `P_ki F_i = 0`
  have hPF : ∀ i k, blk P k i * F i = 0 := by
    intro i k
    have h1 : ∑ k, ip (blk P k i * F i) (blk P k i * F i) = 0 :=
      le_antisymm (by rw [← hdiag0 i]; exact hD i)
        (Finset.sum_nonneg fun _ _ => ip_self_nonneg _)
    exact eq_zero_of_ip_self ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => ip_self_nonneg _).1
      h1 k (Finset.mem_univ k))
  -- the off-diagonal terms: equality in Cauchy-Schwarz
  have hrel : ∀ i j, i ≠ j → s i • F j = (-2 * s j) • (blk P i j * F i) := by
    intro i j hij
    refine smul_eq_of_ip_eq (hF j) ?_ ?_
    · have := blk_le_quarter hP hP1 hij (F i)
      rwa [hF] at this
    · have := hoff0 i j hij
      simp only [hTdef] at this
      linarith
  have hFzero : ∀ i, s i = 0 → F i = 0 := fun i h =>
    eq_zero_of_ip_self (by rw [hF, h]; ring)
  refine ⟨fun i j hij => ?_, fun i j => ?_⟩
  · by_cases hsi : s i = 0
    · rw [hFzero i hsi, Matrix.mul_zero]
    · have e := congrArg (fun M => Mᴴ * F i) (hrel i j hij)
      simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, conjTranspose_mul,
        blk_conjTranspose hP.isHermitian, Matrix.mul_assoc, hPF i j, Matrix.mul_zero,
        smul_zero] at e
      exact (smul_eq_zero.1 e).resolve_left hsi
  · by_cases hij : i = j
    · rw [hij]
    by_cases hsj : s j = 0
    · rw [hsj, hFzero j hsj]
      simp
    have hnorm : ip (blk P i j * F i) (blk P i j * F i) = ip (F i) (F i) / 4 := by
      have e := congrArg (fun M => ip M M) (hrel i j hij)
      simp only [ip_smul_smul, hF] at e
      have hsj2 : 0 < s j ^ 2 := by positivity
      rw [hF]
      nlinarith
    have heig := blk_eigen hP hP1 hij (F i) hnorm
    have e := congrArg (fun M => Mᴴ * M) (hrel i j hij)
    simp only [smul_conjTranspose_mul_smul, conjTranspose_mul, blk_conjTranspose hP.isHermitian,
      Matrix.mul_assoc] at e
    rw [heig, Matrix.mul_smul, smul_smul] at e
    rw [e]
    congr 1
    ring

/-- **The tight case with `p, q > 0`.** If `p² + q² = 1` and the core form is `≤ 0`, then all
diagonal terms `⟨F_i, P_ii F_i⟩` vanish and no two rows have positive norm. -/
theorem tight_pq {P : Matrix (A × B) (A × B) ℂ} {Q : Matrix (A × C) (A × C) ℂ}
    (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef) (hQ : Q.PosSemidef) (hQ1 : (1 - Q).PosSemidef)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ^ 2 + q ^ 2 = 1)
    (F : A → Matrix B C ℂ) (s : A → ℝ) (hs : ∀ i, 0 ≤ s i) (hF : ∀ i, ip (F i) (F i) = s i ^ 2)
    (hE : ((∑ i, s i) ^ 2 - ∑ i, s i ^ 2) / 2 +
      (p * ∑ i, ∑ j, ip (F j) (blk P i j * F i) +
        q * ∑ i, ∑ j, ip (F j) (F i * (blk Q i j)ᵀ)) ≤ 0) :
    (∀ i, ip (F i) (blk P i i * F i) = 0) ∧ ∀ i j, i ≠ j → s i = 0 ∨ s j = 0 := by
  set T : A → A → ℝ := fun i j => ip (F j) (p • (blk P i j * F i) + q • (F i * (blk Q i j)ᵀ))
    with hTdef
  set β : A → A → ℝ := fun i j => p * q * (ip (blk P j i * F i) (blk P j i * F i) +
    ip (F i * (blk Q j i)ᵀ) (F i * (blk Q j i)ᵀ)) with hβdef
  set DP : A → ℝ := fun i => ip (F i) (blk P i i * F i) with hDPdef
  set DQ : A → ℝ := fun i => ip (F i) (F i * (blk Q i i)ᵀ) with hDQdef
  have hT : ∀ i j, T i j = p * ip (F j) (blk P i j * F i) + q * ip (F j) (F i * (blk Q i j)ᵀ) :=
    fun i j => by simp only [hTdef, ip_add_right, ip_smul_right]
  have hsymm : ∀ i j, T i j = T j i := fun i j => by
    rw [hT, hT, ip_blk_symm hP.isHermitian, ip_blk_right_symm hQ.isHermitian]
  have hβ : ∀ i j, 0 ≤ β i j := fun i j =>
    mul_nonneg (mul_nonneg hp.le hq.le) (add_nonneg (ip_self_nonneg _) (ip_self_nonneg _))
  have hpq1 : p ^ 2 + q ^ 2 ≤ 1 := hpq.le
  have hsq : ∀ i j, i ≠ j → T i j ^ 2 ≤ s j ^ 2 * (s i ^ 2 / 4 + β i j) := fun i j hij => by
    refine (ip_sq_le _ _).trans ?_
    have h := row_bound hP hP1 hQ hQ1 hp.le hq.le hpq1 hij (F i)
    rw [hF i] at h
    rw [hF j]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hoff : ∀ i j, i ≠ j → -((β i j + β j i) / 2) ≤ T i j + s i * s j / 2 := by
    intro i j hij
    refine pair_bound (hs i) (hs j) (hβ i j) (hβ j i) (hsq i j hij) ?_
    rw [hsymm i j]
    exact hsq j i hij.symm
  have hp1 : p < 1 := by nlinarith
  have hq1 : q < 1 := by nlinarith
  have hDPnn : ∀ i, 0 ≤ DP i := fun i =>
    le_trans (Finset.sum_nonneg fun _ _ => ip_self_nonneg _) (sum_blk_le hP hP1 i (F i))
  have hDQnn : ∀ i, 0 ≤ DQ i := fun i =>
    le_trans (Finset.sum_nonneg fun _ _ => ip_self_nonneg _) (sum_erase_blk_right_le hQ hQ1 i (F i))
  have hdiag : ∀ i, ∑ j ∈ Finset.univ.erase i, β i j + (p * (1 - q) * DP i + q * (1 - p) * DQ i)
      ≤ T i i := by
    intro i
    have h1 := sum_erase_blk_le hP hP1 i (F i)
    have h2 := sum_erase_blk_right_le hQ hQ1 i (F i)
    have h3 : ∑ j ∈ Finset.univ.erase i, β i j =
        p * q * (∑ j ∈ Finset.univ.erase i, ip (blk P j i * F i) (blk P j i * F i) +
          ∑ j ∈ Finset.univ.erase i, ip (F i * (blk Q j i)ᵀ) (F i * (blk Q j i)ᵀ)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_nonneg hp.le hq.le)
    rw [h3, hT]
    simp only [hDPdef, hDQdef] at h4 ⊢
    nlinarith
  have hsum : ∑ i, ∑ j, T i j = p * ∑ i, ∑ j, ip (F j) (blk P i j * F i) +
      q * ∑ i, ∑ j, ip (F j) (F i * (blk Q i j)ᵀ) := by
    simp only [hT, Finset.sum_add_distrib, Finset.mul_sum]
  have hslack := slack_of_row_dominance hoff hdiag
  rw [hsum] at hslack
  have hσ : ∀ i, p * (1 - q) * DP i + q * (1 - p) * DQ i = 0 := by
    have hnn : ∀ i, 0 ≤ p * (1 - q) * DP i + q * (1 - p) * DQ i := fun i => by
      have := hDPnn i
      have := hDQnn i
      have : 0 ≤ p * (1 - q) := mul_nonneg hp.le (by linarith)
      have : 0 ≤ q * (1 - p) := mul_nonneg hq.le (by linarith)
      positivity
    exact fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).1
      (le_antisymm (by linarith) (Finset.sum_nonneg fun i _ => hnn i)) i (Finset.mem_univ i)
  have hDP0 : ∀ i, DP i = 0 := fun i => by
    have := hσ i
    have h1 := hDPnn i
    have h2 := hDQnn i
    have h3 : 0 < p * (1 - q) := mul_pos hp (by linarith)
    have h4 : 0 < q * (1 - p) := mul_pos hq (by linarith)
    nlinarith
  have hDQ0 : ∀ i, DQ i = 0 := fun i => by
    have := hσ i
    have h3 : 0 < q * (1 - p) := mul_pos hq (by linarith)
    rw [hDP0 i, mul_zero, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_left h3.ne'
  refine ⟨hDP0, fun i j hij => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hsi, hsj⟩ := hcon
  have hsi' : 0 < s i := lt_of_le_of_ne (hs i) (Ne.symm hsi)
  have hsj' : 0 < s j := lt_of_le_of_ne (hs j) (Ne.symm hsj)
  -- the blocks that vanish
  have hPF : ∀ i k, blk P k i * F i = 0 := by
    intro i k
    have h1 := sum_blk_le hP hP1 i (F i)
    have h0 : ip (F i) (blk P i i * F i) = 0 := hDP0 i
    rw [h0] at h1
    exact eq_zero_of_ip_self ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => ip_self_nonneg _).1
      (le_antisymm h1 (Finset.sum_nonneg fun _ _ => ip_self_nonneg _)) k (Finset.mem_univ k))
  have hQF : ∀ i k, k ≠ i → F i * (blk Q k i)ᵀ = 0 := by
    intro i k hki
    have h1 := sum_erase_blk_right_le hQ hQ1 i (F i)
    have h0 : ip (F i) (F i * (blk Q i i)ᵀ) = 0 := hDQ0 i
    rw [h0] at h1
    exact eq_zero_of_ip_self ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => ip_self_nonneg _).1
      (le_antisymm h1 (Finset.sum_nonneg fun _ _ => ip_self_nonneg _)) k
      (Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩))
  have hβ0 : ∀ i j, i ≠ j → β i j = 0 := by
    intro i j hij
    simp only [hβdef, hPF i j, hQF i j (Ne.symm hij)]
    simp [ip]
  have hTii : ∀ i, T i i = 0 := fun i => by
    rw [hT]
    simp only [hDPdef, hDQdef] at hDP0 hDQ0
    rw [hDP0, hDQ0]
    ring
  -- all off-diagonal terms vanish
  have hoffnn : ∀ i j, i ≠ j → 0 ≤ T i j + s i * s j / 2 := fun i j hij => by
    have := hoff i j hij
    rw [hβ0 i j hij, hβ0 j i (Ne.symm hij)] at this
    linarith
  rw [← hsum, row_decomp] at hE
  obtain ⟨-, hoff0⟩ := terms_eq_zero (fun i => (hTii i).ge) hoffnn hE
  -- Cauchy-Schwarz is tight for the pair `i, j`
  set Z := p • (blk P i j * F i) + q • (F i * (blk Q i j)ᵀ) with hZdef
  have hZle : ip Z Z ≤ s i ^ 2 / 4 := by
    have h := row_bound hP hP1 hQ hQ1 hp.le hq.le hpq1 hij (F i)
    have hb : β i j = 0 := hβ0 i j hij
    simp only [hβdef] at hb
    rw [hF i, hb] at h
    simpa using h
  have hrel : s i • F j = (-2 * s j) • Z := by
    refine smul_eq_of_ip_eq (hF j) hZle ?_
    have := hoff0 i j hij
    simp only [hTdef] at this
    linarith
  have hZeq : ip Z Z = s i ^ 2 / 4 := by
    have e := congrArg (fun M => ip M M) hrel
    simp only [ip_smul_smul, hF] at e
    have hsj2 : 0 < s j ^ 2 := by positivity
    nlinarith
  -- both parts of `Z` have norm `s_i/2`
  have hcross : ip (blk P i j * F i) (F i * (blk Q i j)ᵀ) = 0 := by
    rw [ip_cross hP.isHermitian hQ.isHermitian, hPF i j, hQF i j (Ne.symm hij)]
    simp [ip]
  have hPle := blk_le_quarter hP hP1 hij (F i)
  have hQle := blk_right_le_quarter hQ hQ1 hij (F i)
  rw [hF i] at hPle hQle
  have hZexp := ip_self_comb p q (blk P i j * F i) (F i * (blk Q i j)ᵀ)
  rw [← hZdef, hZeq, hcross] at hZexp
  have hp2 : 0 < p ^ 2 := by positivity
  have hq2 : 0 < q ^ 2 := by positivity
  have hQeq : ip (F i * (blk Q i j)ᵀ) (F i * (blk Q i j)ᵀ) = ip (F i) (F i) / 4 := by
    rw [hF i]
    nlinarith
  have hPeq : ip (blk P i j * F i) (blk P i j * F i) = s i ^ 2 / 4 := by nlinarith
  -- Lyu's contradiction: apply `P_ij` on the left and `Q_jiᵀ` on the right
  have heig := blk_right_eigen hQ hQ1 hij (F i) hQeq
  have k1 : blk P i j * F j * (blk Q j i)ᵀ = 0 := by rw [hPF j i, Matrix.zero_mul]
  have k2 : blk P i j * (blk P i j * F i) * (blk Q j i)ᵀ = 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hQF i j (Ne.symm hij), Matrix.mul_zero,
      Matrix.mul_zero]
  have k3 : blk P i j * (F i * (blk Q i j)ᵀ) * (blk Q j i)ᵀ =
      (1 / 4 : ℝ) • (blk P i j * F i) := by
    rw [Matrix.mul_assoc, heig, Matrix.mul_smul]
  have e := congrArg (fun M => blk P i j * M * (blk Q j i)ᵀ) hrel
  simp only [hZdef, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul] at e
  rw [k1, k2, k3] at e
  simp only [smul_zero, zero_add, smul_smul] at e
  have hX : blk P i j * F i = 0 := by
    have e' := e.symm
    rw [smul_eq_zero] at e'
    rcases e' with h | h
    · exfalso
      have : -2 * s j * (q * (1 / 4)) ≠ 0 := by
        have := hsj'.ne'
        have := hq.ne'
        positivity
      exact this h
    · exact h
  rw [hX] at hPeq
  have : (0 : ℝ) < s i ^ 2 / 4 := by positivity
  simp [ip] at hPeq
  linarith

end Tight

end E32
