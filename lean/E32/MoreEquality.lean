module

public import E32.MoreBasic
public import E32.MoreSplit
public import E32.MorePurify

/-!
# OQM E32, further claims: the equality cases

Lyu (arXiv:2611.40361v2, paragraph "Equality" after the proof of Theorem 1): equality
`N_AB² + N_AC² = N_A²` holds exactly when `ψ = Ψ_{AB₁} ⊗ Ψ_{B₂C}` for a splitting
`H_B ⊇ H_{B₁} ⊗ H_{B₂}`, or the same with `B` and `C` exchanged (`equalityCases`).

* "If": `negativities_of_splitsB`, `negativities_of_splitsC` (`E32/MoreSplit.lean`).
* "Only if": rotate `A` so that the rows are orthogonal. At the optimal witnesses the core form
  of `E32/Blocks.lean` equals `N_A - p N_AB - q N_AC` (`exists_core_value`). If `N_AC = 0`, then
  `N_AB = N_A`, the form with `p = 1, q = 0` is `0`, and `tight_q0` with `splitsB_of_rows` gives
  `SplitsB` (`splitsB_of_eq`); `N_AB = 0` is the same after exchanging `B` and `C`. If both
  shares are positive, `(p, q)` is the unit vector along `(N_AB, N_AC)`, the form is `0`, and
  `tight_pq` forces `N_AB = 0` (`not_both_pos`), a contradiction.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace E32

section Value

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- **The core form at the optimal witnesses.** For a normalized state with orthogonal rows there
are effects `P`, `Q` with `∑_{i,j} ⟨F_j, P_ij F_i⟩ = -N_AB`, `∑_{i,j} ⟨F_j, F_i Q_ijᵀ⟩ = -N_AC`,
and `½((∑ s)² - ∑ s²) = N_A`. -/
theorem exists_core_value (ψ : A × B × C → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (horth : ∀ k l, k ≠ l → ∑ y, ψ (k, y) * star (ψ (l, y)) = 0) :
    ∃ (P : Matrix (A × B) (A × B) ℂ) (Q : Matrix (A × C) (A × C) ℂ),
      P.PosSemidef ∧ (1 - P).PosSemidef ∧ Q.PosSemidef ∧ (1 - Q).PosSemidef ∧
      ∑ i, ∑ j, ip (rows ψ j) (blk P i j * rows ψ i) = -negativity (reducedAB ψ) ∧
      ∑ i, ∑ j, ip (rows ψ j) (rows ψ i * (blk Q i j)ᵀ) = -negativity (reducedAC ψ) ∧
      ((∑ i, weight ψ i) ^ 2 - ∑ i, weight ψ i ^ 2) / 2 = negativity (pureState ψ) := by
  obtain ⟨P, hP, hP1, hPtr⟩ :=
    exists_effect (isHermitian_partialTranspose (isHermitian_reducedAB ψ))
  obtain ⟨Q, hQ, hQ1, hQtr⟩ :=
    exists_effect (isHermitian_partialTranspose (isHermitian_reducedAC ψ))
  have hAB : ∑ i, ∑ j, ip (rows ψ j) (blk P i j * rows ψ i) =
      (P * partialTranspose (reducedAB ψ)).trace.re := by
    rw [trace_mul_partialTranspose_reducedAB, Complex.re_sum]
    simp only [Complex.re_sum, ip]
  have hAC : ∑ i, ∑ j, ip (rows ψ j) (rows ψ i * (blk Q i j)ᵀ) =
      (Q * partialTranspose (reducedAC ψ)).trace.re := by
    rw [trace_mul_partialTranspose_reducedAC, Complex.re_sum]
    simp only [Complex.re_sum, ip]
  have hpure := trace_pureState_eq_one hψ
  have htrAB : (partialTranspose (reducedAB ψ)).trace.re = 1 := by
    rw [trace_partialTranspose, trace_reducedAB, hpure, Complex.one_re]
  have htrAC : (partialTranspose (reducedAC ψ)).trace.re = 1 := by
    rw [trace_partialTranspose, trace_reducedAC, hpure, Complex.one_re]
  refine ⟨P, Q, hP, hP1, hQ, hQ1, ?_, ?_, ?_⟩
  · rw [hAB, hPtr, htrAB]
    rfl
  · rw [hAC, hQtr, htrAC]
    rfl
  · rw [sum_weight_sq, hψ, negativity_pureState_of_orthogonal ψ horth]

omit [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
/-- A row of weight zero vanishes. -/
theorem rows_eq_zero {ψ : A × B × C → ℂ} {i : A} (h : weight ψ i = 0) : rows ψ i = 0 := by
  ext b c
  exact row_eq_zero_of_weight h (b, c)

/-- **One share carries all the negativity.** For orthogonal rows, `N_AB = N_A` gives
`F_jᴴ F_i = 0` for `i ≠ j` and `s_j² F_iᴴ F_i = s_i² F_jᴴ F_j`. -/
theorem gram_of_eq (ψ : A × B × C → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (horth : ∀ k l, k ≠ l → ∑ y, ψ (k, y) * star (ψ (l, y)) = 0)
    (h : negativity (reducedAB ψ) = negativity (pureState ψ)) :
    (∀ i j, i ≠ j → (rows ψ j)ᴴ * rows ψ i = 0) ∧
      ∀ i j, (weight ψ j ^ 2) • ((rows ψ i)ᴴ * rows ψ i) =
        (weight ψ i ^ 2) • ((rows ψ j)ᴴ * rows ψ j) := by
  obtain ⟨P, -, hP, hP1, -, -, hAB, -, hz⟩ := exists_core_value ψ hψ horth
  refine tight_q0 hP hP1 (rows ψ) (weight ψ) (weight_nonneg ψ) (ip_rows ψ) ?_
  rw [hz, hAB, h, add_neg_cancel]

/-- **Both shares positive is impossible at equality** (Lyu: "It remains to show that Eq. (1) is
strict when `N_AB, N_AC > 0`"). -/
theorem not_both_pos (ψ : A × B × C → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (horth : ∀ k l, k ≠ l → ∑ y, ψ (k, y) * star (ψ (l, y)) = 0)
    (hx : 0 < negativity (reducedAB ψ)) (hy : 0 < negativity (reducedAC ψ))
    (heq : negativity (reducedAB ψ) ^ 2 + negativity (reducedAC ψ) ^ 2 =
      negativity (pureState ψ) ^ 2) : False := by
  obtain ⟨P, Q, hP, hP1, hQ, hQ1, hAB, hAC, hz⟩ := exists_core_value ψ hψ horth
  obtain ⟨hz0, -, -⟩ := negativity_nonneg_three hψ
  set x := negativity (reducedAB ψ)
  set y := negativity (reducedAC ψ)
  set z := negativity (pureState ψ)
  have hzpos : 0 < z := by
    rcases hz0.lt_or_eq with h | h
    · exact h
    · rw [← h] at heq
      nlinarith
  have hpq : (x / z) ^ 2 + (y / z) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, heq, div_self (by positivity)]
  have h1 : x / z * x + y / z * y = z := by
    field_simp
    linarith
  have hE : ((∑ i, weight ψ i) ^ 2 - ∑ i, weight ψ i ^ 2) / 2 +
      (x / z * ∑ i, ∑ j, ip (rows ψ j) (blk P i j * rows ψ i) +
        y / z * ∑ i, ∑ j, ip (rows ψ j) (rows ψ i * (blk Q i j)ᵀ)) ≤ 0 := by
    rw [hz, hAB, hAC]
    have h2 : z + (x / z * -x + y / z * -y) = z - (x / z * x + y / z * y) := by ring
    rw [h2, h1, sub_self]
  obtain ⟨hD, hpair⟩ := tight_pq hP hP1 hQ hQ1 (div_pos hx hzpos) (div_pos hy hzpos) hpq
    (rows ψ) (weight ψ) (weight_nonneg ψ) (ip_rows ψ) hE
  have h0 : ∑ i, ∑ j, ip (rows ψ j) (blk P i j * rows ψ i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      exact hD i
    · rcases hpair i j hij with h | h
      · rw [rows_eq_zero h]
        simp [ip]
      · rw [rows_eq_zero h]
        simp [ip]
  rw [hAB] at h0
  linarith

end Value

section Rot

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Rotating the first party by a unitary changes none of the three negativities. -/
theorem negativities_rot {U : Matrix A A ℂ} (hU : U ∈ unitaryGroup A ℂ) (ψ : A × B × C → ℂ) :
    negativity (reducedAB (rot U ψ)) = negativity (reducedAB ψ) ∧
      negativity (reducedAC (rot U ψ)) = negativity (reducedAC ψ) ∧
      negativity (pureState (rot U ψ)) = negativity (pureState ψ) := by
  have h1 := negativity_kron_conj hU (reducedAB ψ)
  have h2 := negativity_kron_conj hU (reducedAC ψ)
  have h3 := negativity_kron_conj hU (pureState ψ)
  rw [← reducedAB_rot] at h1
  rw [← reducedAC_rot] at h2
  rw [← pureState_rot] at h3
  exact ⟨h1, h2, h3⟩

end Rot

/-- **Equality with `N_AB = N_A`** (the disentangling theorem of He and Vidal, which Lyu cites):
`ψ = Ψ_{AB₁} ⊗ Ψ_{B₂C}` up to a unitary on `B`. -/
theorem splitsB_of_eq {dA dB dC : ℕ} (ψ : Fin dA × Fin dB × Fin dC → ℂ)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (h : negativity (reducedAB ψ) = negativity (pureState ψ)) :
    SplitsB ψ := by
  obtain ⟨U, hU, horth⟩ := exists_rot_orthogonal ψ
  have hφ : ∑ x, ‖rot U ψ x‖ ^ 2 = 1 := by rw [sum_norm_sq_rot hU]; exact hψ
  obtain ⟨r1, -, r3⟩ := negativities_rot hU ψ
  obtain ⟨h0, h1⟩ := gram_of_eq (rot U ψ) hφ horth (by rw [r1, r3, h])
  have hV : Uᴴ ∈ unitaryGroup (Fin dA) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hU
  have hVU : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.1 hU
  refine splitsB_of_rows hV (rows (rot U ψ)) (weight (rot U ψ)) (ip_rows _)
    (by rw [sum_weight_sq, hφ]) h0 h1 ψ fun a b c => ?_
  have e := congrFun (rot_rot hVU ψ) (a, b, c)
  rw [← e]
  rfl

/-- **OQM E32, equality cases** (Lyu, arXiv:2611.40361v2, paragraph "Equality"). For a normalized
pure state, `N_AB² + N_AC² = N_A²` holds exactly when `ψ = Ψ_{AB₁} ⊗ Ψ_{B₂C}` or
`ψ = Ψ_{AC₁} ⊗ Ψ_{C₂B}`, up to a unitary on the split party. -/
theorem equalityCases : EqualityCases := by
  intro dA dB dC ψ hψ
  obtain ⟨hz, hx, hy⟩ := negativity_nonneg_three hψ
  constructor
  · intro heq
    by_cases hy0 : negativity (reducedAC ψ) = 0
    · left
      refine splitsB_of_eq ψ hψ ((pow_left_inj₀ hx hz two_ne_zero).1 ?_)
      rw [hy0] at heq
      linarith
    · by_cases hx0 : negativity (reducedAB ψ) = 0
      · right
        rw [← splitsB_swapBC_iff]
        refine splitsB_of_eq (swapBC ψ) (by rw [sum_norm_sq_swapBC]; exact hψ) ?_
        rw [reducedAB_swapBC, negativity_pureState_swapBC]
        refine (pow_left_inj₀ hy hz two_ne_zero).1 ?_
        rw [hx0] at heq
        linarith
      · exfalso
        obtain ⟨U, hU, horth⟩ := exists_rot_orthogonal ψ
        obtain ⟨r1, r2, r3⟩ := negativities_rot hU ψ
        refine not_both_pos (rot U ψ) (by rw [sum_norm_sq_rot hU]; exact hψ) horth ?_ ?_ ?_
        · rw [r1]
          exact lt_of_le_of_ne hx (Ne.symm hx0)
        · rw [r2]
          exact lt_of_le_of_ne hy (Ne.symm hy0)
        · rw [r1, r2, r3, heq]
  · rintro (h | h)
    · obtain ⟨h1, h2⟩ := negativities_of_splitsB h
      rw [h1, h2]
      ring
    · obtain ⟨h1, h2⟩ := negativities_of_splitsC h
      rw [h1, h2]
      ring

end E32
