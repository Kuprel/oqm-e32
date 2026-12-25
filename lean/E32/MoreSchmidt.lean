module

public import E32.MoreTangle
public import E32.MoreUnitary
public import E32.MoreLemma1
public import E32.MoreWitness

/-!
# OQM E32, further claims: the quadratic form Eq. (3), and strictness

Lyu (arXiv:2611.40361v2, "Witness form", Eq. (3)): for `ψ = ∑_i s_i |u_i⟩_A |w_i⟩_BC` in Schmidt
form, `sᵀ M s = N_A + Tr Wψ^{T_A}` (`schmidtWitnessIdentity`).

* `N_A = ∑_{i<j} s_i s_j` and `∑_i s_i² = ∑ |ψ|²` (`negativity_schmidt`): a unitary on `A` that
  maps `ū_i` to a computational basis vector `e_i` turns `ψ` into the state with orthogonal rows
  `s_i w_i`, where `E32/MoreBasic.lean` gives `N_A = ((∑_i s_i)² - 1)/2`.
* `Tr Wψ^{T_A} = ∑_{i,j} s_i s_j ⟨w_j|Z_ij|w_i⟩` with the blocks `Z_ij` in the basis `ū_i`
  (`trace_witnessOp_schmidt`), from the row formulas of `E32/Main.lean`.

Lyu ("Equality"): Eq. (1) is strict when `N_AB, N_AC > 0` (`strictMonogamy`).
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E32

section Trace

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] {r : ℕ}

omit [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
/-- The rows of a Schmidt form: `ψ(a, ·) = ∑_i s_i u_i(a) w_i`. -/
theorem rows_schmidt {ψ : A × B × C → ℂ} {s : Fin r → ℝ} {u : Fin r → A → ℂ}
    {w : Fin r → B × C → ℂ} (h : ∀ a b c, ψ (a, b, c) = ∑ i, (s i : ℂ) * u i a * w i (b, c))
    (a : A) : rows ψ a = ∑ i, ((s i : ℂ) * u i a) • toMat (w i) := by
  ext b c
  rw [rows, of_apply, h, Matrix.sum_apply]
  rfl

omit [Fintype A] [DecidableEq A] in
/-- The blocks in the basis `ū_i`: `⟨ū_i|P|ū_j⟩ = ∑_{a,a'} u_i(a) conj(u_j(a')) P_{aa'}`. -/
theorem schmidtBlock_conj {X : Type*} [Fintype A] (u : Fin r → A → ℂ)
    (P : Matrix (A × X) (A × X) ℂ) (i j : Fin r) :
    schmidtBlock (fun i a => star (u i a)) P i j =
      ∑ a, ∑ a', (u i a * star (u j a')) • blk P a a' := by
  ext x x'
  simp only [schmidtBlock, of_apply, star_star, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    blk, submatrix_apply]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring

omit [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
/-- Sesquilinearity of `(X, Y) ↦ Tr(Xᴴ T(Y))` for a linear `T`. -/
theorem trace_sum_sesq {ι : Type*} [Fintype ι] (x y : ι → ℂ) (X Y : ι → Matrix B C ℂ)
    (T : Matrix B C ℂ → Matrix B C ℂ) (hT : ∀ (c : ℂ) Y Y', T (c • Y + Y') = c • T Y + T Y') :
    ((∑ j, x j • X j)ᴴ * T (∑ i, y i • Y i)).trace =
      ∑ i, ∑ j, star (x j) * y i * ((X j)ᴴ * T (Y i)).trace := by
  have hT0 : T 0 = 0 := by
    have h := hT 1 0 0
    rw [smul_zero, add_zero, one_smul] at h
    exact left_eq_add.mp h
  have hsum : ∀ (s : Finset ι), T (∑ i ∈ s, y i • Y i) = ∑ i ∈ s, y i • T (Y i) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, hT0]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hT, ih]
  rw [hsum, conjTranspose_sum, Matrix.sum_mul, trace_sum]
  simp only [Matrix.mul_sum, trace_sum, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq A] [DecidableEq B] in
/-- `Tr(P ρ_AB^{T_A}) = ∑_{i,j} s_i s_j ⟨w_j|P_ij ⊗ I|w_i⟩`, blocks in the basis `ū_i`. -/
theorem trace_kron_one_schmidt {ψ : A × B × C → ℂ} {s : Fin r → ℝ} {u : Fin r → A → ℂ}
    {w : Fin r → B × C → ℂ} (h : ∀ a b c, ψ (a, b, c) = ∑ i, (s i : ℂ) * u i a * w i (b, c))
    (P : Matrix (A × B) (A × B) ℂ) :
    (P * partialTranspose (reducedAB ψ)).trace = ∑ i, ∑ j, (s i : ℂ) * s j *
      (star (w j) ⬝ᵥ ((schmidtBlock (fun i a => star (u i a)) P i j ⊗ₖ (1 : Matrix C C ℂ)) *ᵥ
        w i)) := by
  rw [trace_mul_partialTranspose_reducedAB]
  simp only [rows_schmidt h, dotProduct_kron_one, schmidtBlock_conj]
  have e1 : ∀ a a', ((∑ j, ((s j : ℂ) * u j a') • toMat (w j))ᴴ *
      (blk P a a' * ∑ i, ((s i : ℂ) * u i a) • toMat (w i))).trace =
      ∑ i, ∑ j, star ((s j : ℂ) * u j a') * ((s i : ℂ) * u i a) *
        ((toMat (w j))ᴴ * (blk P a a' * toMat (w i))).trace := fun a a' =>
    trace_sum_sesq _ _ _ _ (fun Y => blk P a a' * Y) fun c Y Y' => by
      rw [Matrix.mul_add, Matrix.mul_smul]
  have e2 : ∀ i j, ((toMat (w j))ᴴ * ((∑ a, ∑ a', (u i a * star (u j a')) • blk P a a') *
      toMat (w i))).trace = ∑ a, ∑ a', u i a * star (u j a') *
        ((toMat (w j))ᴴ * (blk P a a' * toMat (w i))).trace := by
    intro i j
    simp only [Matrix.sum_mul, Matrix.mul_sum, trace_sum, Matrix.smul_mul, Matrix.mul_smul,
      trace_smul, smul_eq_mul]
  simp only [e1, e2, Finset.mul_sum]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, a]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [star_mul', star_ofReal']
  ring

omit [DecidableEq A] [DecidableEq C] in
/-- `Tr(Q ρ_AC^{T_A}) = ∑_{i,j} s_i s_j ⟨w_j|I ⊗ Q_ij|w_i⟩`, blocks in the basis `ū_i`. -/
theorem trace_one_kron_schmidt {ψ : A × B × C → ℂ} {s : Fin r → ℝ} {u : Fin r → A → ℂ}
    {w : Fin r → B × C → ℂ} (h : ∀ a b c, ψ (a, b, c) = ∑ i, (s i : ℂ) * u i a * w i (b, c))
    (Q : Matrix (A × C) (A × C) ℂ) :
    (Q * partialTranspose (reducedAC ψ)).trace = ∑ i, ∑ j, (s i : ℂ) * s j *
      (star (w j) ⬝ᵥ (((1 : Matrix B B ℂ) ⊗ₖ schmidtBlock (fun i a => star (u i a)) Q i j) *ᵥ
        w i)) := by
  rw [trace_mul_partialTranspose_reducedAC]
  simp only [rows_schmidt h, dotProduct_one_kron, schmidtBlock_conj]
  have e1 : ∀ a a', ((∑ j, ((s j : ℂ) * u j a') • toMat (w j))ᴴ *
      ((∑ i, ((s i : ℂ) * u i a) • toMat (w i)) * (blk Q a a')ᵀ)).trace =
      ∑ i, ∑ j, star ((s j : ℂ) * u j a') * ((s i : ℂ) * u i a) *
        ((toMat (w j))ᴴ * (toMat (w i) * (blk Q a a')ᵀ)).trace := fun a a' =>
    trace_sum_sesq _ _ _ _ (fun Y => Y * (blk Q a a')ᵀ) fun c Y Y' => by
      rw [Matrix.add_mul, Matrix.smul_mul]
  have e2 : ∀ i j, ((toMat (w j))ᴴ * (toMat (w i) *
      (∑ a, ∑ a', (u i a * star (u j a')) • blk Q a a')ᵀ)).trace = ∑ a, ∑ a', u i a *
        star (u j a') * ((toMat (w j))ᴴ * (toMat (w i) * (blk Q a a')ᵀ)).trace := by
    intro i j
    simp only [transpose_sum, transpose_smul, Matrix.mul_sum, trace_sum, Matrix.mul_smul,
      trace_smul, smul_eq_mul]
  simp only [e1, e2, Finset.mul_sum]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, a]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [star_mul', star_ofReal']
  ring

omit [DecidableEq A] in
/-- `Tr Wψ^{T_A} = ∑_{i,j} s_i s_j ⟨w_j|Z_ij|w_i⟩`, blocks in the basis `ū_i`. -/
theorem trace_witnessOp_schmidt {ψ : A × B × C → ℂ} {s : Fin r → ℝ} {u : Fin r → A → ℂ}
    {w : Fin r → B × C → ℂ} (h : ∀ a b c, ψ (a, b, c) = ∑ i, (s i : ℂ) * u i a * w i (b, c))
    (p q : ℝ) (P : Matrix (A × B) (A × B) ℂ) (Q : Matrix (A × C) (A × C) ℂ) :
    (witnessOp p q P Q * partialTranspose (pureState ψ)).trace = ∑ i, ∑ j, (s i : ℂ) * s j *
      (star (w j) ⬝ᵥ (blockZ p q (fun i a => star (u i a)) P Q i j *ᵥ w i)) := by
  rw [trace_witnessOp, trace_kron_one_schmidt h, trace_one_kron_schmidt h, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [blockZ, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

end Trace

section Negativity

variable {dA dB dC r : ℕ}

/-- A unit vector: `∑ ‖v‖² = 1` from `∑ conj(v) v = 1`. -/
theorem sum_norm_sq_of_unit {Y : Type*} [Fintype Y] {v : Y → ℂ}
    (hv : ∑ y, star (v y) * v y = 1) : ∑ y, ‖v y‖ ^ 2 = 1 := by
  have h : ∑ y, star (v y) * v y = ((∑ y, ‖v y‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  rw [h] at hv
  exact_mod_cast hv

/-- **`N_A = ∑_{i<j} s_i s_j`** for a Schmidt form (Vidal and Werner), in the form
`N_A = ((∑_i s_i)² - 1)/2`, together with `∑ |ψ|² = ∑_i s_i²`. -/
theorem negativity_schmidt {ψ : Fin dA × Fin dB × Fin dC → ℂ} {s : Fin r → ℝ}
    {u : Fin r → Fin dA → ℂ} {w : Fin r → Fin dB × Fin dC → ℂ} (hform : IsSchmidtForm ψ s u w) :
    negativity (pureState ψ) = ((∑ i, s i) ^ 2 - 1) / 2 ∧ ∑ x, ‖ψ x‖ ^ 2 = ∑ i, s i ^ 2 := by
  obtain ⟨hs, hu, hw, h4⟩ := hform
  obtain ⟨e, he, U, hU, hUe⟩ := exists_unitary_extend u hu
  have hV : star U ∈ unitaryGroup (Fin dA) ℂ := Unitary.star_mem hU
  have hUU : star U * U = 1 := mem_unitaryGroup_iff'.1 hU
  set R := rot (star U) ψ with hRdef
  -- the rows of the rotated state: `s_i w_i` at `e i`, zero elsewhere
  have hR : ∀ k y, R (k, y) = ∑ i, (if k = e i then (s i : ℂ) else 0) * w i y := by
    intro k y
    have e1 : ∀ i, ∑ a, star U k a * u i a = if k = e i then 1 else 0 := by
      intro i
      rw [← Matrix.one_apply, ← hUU, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun a _ => by rw [hUe]
    simp only [hRdef, rot, h4, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e2 := e1 i
    calc ∑ a, star U k a * ((s i : ℂ) * u i a * w i y)
        = (s i : ℂ) * w i y * ∑ a, star U k a * u i a := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = _ := by
          rw [e2]
          split_ifs <;> ring
  have hR1 : ∀ i y, R (e i, y) = (s i : ℂ) * w i y := by
    intro i y
    rw [hR, Finset.sum_eq_single i]
    · rw [ite_eq_left rfl]
    · intro j _ hji
      rw [ite_eq_right fun h => hji (he h).symm, zero_mul]
    · simp
  have hR0 : ∀ k, (∀ i, e i ≠ k) → ∀ y, R (k, y) = 0 := by
    intro k hk y
    rw [hR]
    exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right fun h => hk i h.symm, zero_mul]
  -- orthogonal rows
  have horth : ∀ k l, k ≠ l → ∑ y, R (k, y) * star (R (l, y)) = 0 := by
    intro k l hkl
    by_cases hk : ∃ i, e i = k
    · by_cases hl : ∃ j, e j = l
      · obtain ⟨i, rfl⟩ := hk
        obtain ⟨j, rfl⟩ := hl
        have hij : j ≠ i := fun h => hkl (h ▸ rfl)
        have e3 := hw j i
        rw [ite_eq_right hij] at e3
        simp only [hR1, star_mul', star_ofReal']
        calc ∑ y, (s i : ℂ) * w i y * ((s j : ℂ) * star (w j y))
            = (s i : ℂ) * s j * ∑ y, star (w j y) * w i y := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun y _ => by ring
          _ = 0 := by rw [e3, mul_zero]
      · push Not at hl
        exact Finset.sum_eq_zero fun y _ => by rw [hR0 l hl y, star_zero, mul_zero]
    · push Not at hk
      exact Finset.sum_eq_zero fun y _ => by rw [hR0 k hk y, zero_mul]
  -- the weights
  have hW1 : ∀ i, weight R (e i) = s i := by
    intro i
    have e4 : ∑ y, ‖R (e i, y)‖ ^ 2 = s i ^ 2 := by
      simp only [hR1, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [← Finset.mul_sum, sum_norm_sq_of_unit ((hw i i).trans (ite_eq_left rfl)), mul_one]
    rw [weight, e4, Real.sqrt_sq (hs i).le]
  have hW0 : ∀ k, (∀ i, e i ≠ k) → weight R k = 0 := by
    intro k hk
    rw [weight]
    simp [hR0 k hk]
  have hsum : ∀ f : ℝ → ℝ, f 0 = 0 → ∑ k, f (weight R k) = ∑ i, f (s i) := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) fun k _ hk => by
      rw [hW0 k fun i h => hk (Finset.mem_image.2 ⟨i, Finset.mem_univ i, h⟩), hf],
      Finset.sum_image fun i _ j _ h => he h]
    exact Finset.sum_congr rfl fun i _ => by rw [hW1]
  have h5 : ∑ k, weight R k = ∑ i, s i := hsum (fun x => x) rfl
  have h6 : ∑ k, weight R k ^ 2 = ∑ i, s i ^ 2 := hsum (fun x => x ^ 2) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [← (negativities_rot hV ψ).2.2, negativity_pureState_of_orthogonal R horth, h5]
  · rw [← sum_norm_sq_rot hV ψ, ← sum_weight_sq, h6]

/-- **Eq. (3)** (Lyu, arXiv:2611.40361v2, "Witness form"): `sᵀ M s = N_A + Tr Wψ^{T_A}`. -/
theorem schmidtWitnessIdentity : SchmidtWitnessIdentity := by
  intro dA dB dC r ψ s u w hform hψ P Q p q
  obtain ⟨hN, hnorm⟩ := negativity_schmidt hform
  rw [hψ] at hnorm
  set D : Fin r → Fin r → ℂ := fun i j =>
    star (w j) ⬝ᵥ (blockZ p q (fun i a => star (u i a)) P Q i j *ᵥ w i) with hD
  have hM : ∀ i j, rowMatrix p q (fun i a => star (u i a)) w P Q i j =
      (if i = j then 0 else 1 / 2) + (D i j).re := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [rowMatrix, ite_eq_left rfl, ite_eq_left rfl, zero_add]
    · rw [rowMatrix, ite_eq_right hij, ite_eq_right hij]
  have htr : (witnessOp p q P Q * partialTranspose (pureState ψ)).trace.re =
      ∑ i, ∑ j, s i * s j * (D i j).re := by
    rw [trace_witnessOp_schmidt hform.2.2.2, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
  have hhalf : ∑ i, ∑ j, s i * (if i = j then (0 : ℝ) else 1 / 2) * s j =
      ((∑ i, s i) ^ 2 - ∑ i, s i ^ 2) / 2 := by
    have e1 : ∀ i, ∑ j, s i * (if i = j then (0 : ℝ) else 1 / 2) * s j =
        (s i * ∑ j, s j - s i ^ 2) / 2 := by
      intro i
      have e2 : ∀ j, s i * (if i = j then (0 : ℝ) else 1 / 2) * s j =
          s i * s j / 2 - (if i = j then s i * s j / 2 else 0) := by
        intro j
        split_ifs <;> ring
      simp only [e2, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ← Finset.sum_div, ← Finset.mul_sum]
      ring
    simp only [e1]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, pow_two (∑ i, s i)]
  have e5 : ∀ i j, s i * rowMatrix p q (fun i a => star (u i a)) w P Q i j * s j =
      s i * (if i = j then (0 : ℝ) else 1 / 2) * s j + s i * s j * (D i j).re := by
    intro i j
    rw [hM]
    ring
  rw [hN, htr]
  simp only [e5, Finset.sum_add_distrib, hhalf, ← hnorm]

end Negativity

/-- **Strictness** (Lyu, "Equality"): Eq. (1) is strict when `N_AB, N_AC > 0`. -/
theorem strictMonogamy : StrictMonogamy := by
  intro dA dB dC ψ hψ hx hy
  rcases lt_or_eq_of_le (negativityMonogamy dA dB dC ψ hψ) with h | h
  · exact h
  · have h0 : residualA ψ = 0 := by
      unfold residualA
      linarith
    rcases shares_of_residual_eq_zero hψ h0 with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd h1 hy.ne'
    · exact absurd h1 hx.ne'

end E32
