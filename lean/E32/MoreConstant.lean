module

public import E32.MoreSplit

/-!
# OQM E32, further claims: sharpness of the constant

Lyu (arXiv:2611.40361v2, after Theorem 1): "The state `ψ = Φ_AB ⊗ |0⟩_C`, with `Φ_AB` entangled, has
`N_AC = 0` and `N_AB = N_A`." The state `Φ ⊗ |0⟩` is a split state (`SplitsB`) with `B₁ = B` and a
one-dimensional `B₂`, so `negativities_of_splitsB` gives `N_AC = 0` and `N_AB = N_A`
(`constantEquality`); an entangled `Φ` gives a state that is not a product across `A|BC`, so
`N_A > 0`. For the maximally entangled state `Φ_d` the rows are orthogonal with norms `1/√d`, so
`N_A = ((d · d^{-1/2})² - 1)/2 = (d - 1)/2` (`maxEntangledEquality`). With `d = 2` the inequality
`N_AB² + N_AC² ≤ c N_A²` fails for every `c < 1` (`constantSharp`).
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E32

/-- `Φ ⊗ |0⟩` is a split state, with `B₁ = B`, `B₂ = C^1` and `Ψ₂ = |0⟩|0⟩`. -/
theorem splitsB_withZeroC {dA dB dC : ℕ} {Φ : Fin dA × Fin dB → ℂ}
    (hΦ : ∑ x, ‖Φ x‖ ^ 2 = 1) : SplitsB (withZeroC dC Φ) := by
  refine ⟨dB, 1, fun x => x.1, fun x y h => Prod.ext h (Subsingleton.elim _ _), 1,
    one_mem _, Φ, fun y => if y.2 = 0 then 1 else 0, hΦ, ?_, ?_⟩
  · rw [Fintype.sum_prod_type, Fin.sum_univ_one, Finset.sum_eq_single 0]
    · simp
    · intro c _ hc
      simp [hc]
    · simp
  · intro a b c
    simp only [withZeroC, Fin.sum_univ_one, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    split_ifs <;> simp

/-- The norm of `Φ ⊗ |0⟩` is the norm of `Φ`. -/
theorem sum_norm_sq_withZeroC {dA dB dC : ℕ} (Φ : Fin dA × Fin dB → ℂ) :
    ∑ x, ‖withZeroC dC Φ x‖ ^ 2 = ∑ x, ‖Φ x‖ ^ 2 := by
  simp only [Fintype.sum_prod_type, withZeroC]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single 0]
  · simp
  · intro c _ hc
    simp [hc]
  · simp

/-- **Sharpness of the constant** (Lyu, after Theorem 1). For every unit vector `Φ` on `A × B`, the
state `Φ ⊗ |0⟩_C` has `N_AC = 0` and `N_AB = N_A`, hence equality in Theorem 1, and `N_A > 0` when
`Φ` is entangled. -/
theorem constantEquality : ConstantEquality := by
  intro dA dB dC Φ hΦ
  obtain ⟨h1, h2⟩ := negativities_of_splitsB (splitsB_withZeroC (dC := dC) hΦ)
  refine ⟨h1, h2, by rw [h1, h2]; ring, fun hent => ?_⟩
  refine negativity_pureState_pos_of_not_product (by rw [sum_norm_sq_withZeroC, hΦ]) ?_
  rintro ⟨α, φ, h⟩
  refine hent ⟨α, fun b => φ (b, 0), fun a b => ?_⟩
  have := h a b 0
  simpa [withZeroC] using this

/-- The rows of `Φ_d ⊗ |0⟩` are orthogonal. -/
theorem maxEnt_orthogonal (d dC : ℕ) :
    ∀ k l, k ≠ l →
      ∑ y, withZeroC dC (maxEnt d) (k, y) * star (withZeroC dC (maxEnt d) (l, y)) = 0 := by
  intro k l hkl
  refine Finset.sum_eq_zero fun y _ => ?_
  obtain ⟨b, c⟩ := y
  by_cases hk : k = b
  · have hl : l ≠ b := fun h => hkl (hk.trans h.symm)
    simp [withZeroC, maxEnt, hl]
  · simp [withZeroC, maxEnt, hk]

/-- The rows of `Φ_d ⊗ |0⟩` have norm `1/√d`. -/
theorem weight_maxEnt {d : ℕ} (hd : 0 < d) (dC : ℕ) (k : Fin d) :
    weight (withZeroC dC (maxEnt d)) k = (√(d : ℝ))⁻¹ := by
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  rw [weight, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single 0]
    · simp only [withZeroC, maxEnt, ite_true, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hsd)]
      exact Real.sqrt_sq (inv_pos.2 hsd).le
    · intro c _ hc
      simp [withZeroC, hc]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [withZeroC, maxEnt, Ne.symm hb]
  · simp

/-- **The maximally entangled case**: `Φ_d ⊗ |0⟩` has `N_AC = 0` and `N_AB = N_A = (d - 1)/2`. -/
theorem maxEntangledEquality : MaxEntangledEquality := by
  intro d dC hd
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hsd2 : √(d : ℝ) ^ 2 = d := Real.sq_sqrt (by positivity)
  have hunit : ∑ x, ‖withZeroC dC (maxEnt d) x‖ ^ 2 = 1 := by
    rw [← sum_weight_sq]
    simp only [weight_maxEnt hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, inv_pow, hsd2]
    field_simp
  have hΦ : ∑ x, ‖maxEnt d x‖ ^ 2 = 1 := by rwa [sum_norm_sq_withZeroC] at hunit
  obtain ⟨h1, h2, -, -⟩ := constantEquality d d dC (maxEnt d) hΦ
  have hA : negativity (pureState (withZeroC dC (maxEnt d))) = ((d : ℝ) - 1) / 2 := by
    rw [negativity_pureState_of_orthogonal _ (maxEnt_orthogonal d dC)]
    simp only [weight_maxEnt hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    congr 1
    field_simp
    rw [hsd2]
    ring
  exact ⟨hunit, h1, h2.trans hA, hA⟩

/-- **The constant `1` cannot be lowered**: for `c < 1` the Bell state `Φ_2 ⊗ |0⟩` violates
`N_AB² + N_AC² ≤ c N_A²`, as `N_AB = N_A = 1/2` and `N_AC = 0`. -/
theorem constantSharp : ConstantSharp := by
  intro c hc
  obtain ⟨hunit, h1, h2, h3⟩ := maxEntangledEquality 2 0 two_pos
  refine ⟨2, 2, 1, withZeroC 0 (maxEnt 2), hunit, ?_⟩
  rw [h1, h2, h3]
  norm_num
  linarith

end E32
