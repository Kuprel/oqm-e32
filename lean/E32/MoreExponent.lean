module

public import E32.MoreSplit

/-!
# OQM E32, further claims: sharpness of the exponent

Lyu (arXiv:2611.40361v2, after Theorem 1): "The three-qubit states `ψ_a = d|000⟩ + a(|101⟩ + |110⟩)`
have `N_AB = N_AC` and `N_AB/N_A → 1/√2` as `a → 0`. Hence `N_AB^α + N_AC^α ≤ N_A^α` fails for every
`α < 2`; for `α ≥ 2` it follows from Eq. (1), since `N_AB, N_AC ≤ N_A`. In particular, the best
linear relation is `N_AB + N_AC ≤ √2 N_A` [...] with the constant attained in the same limit."

* `ψ_a` is symmetric under the exchange of `B` and `C`, so `ρ_AC = ρ_AB` and `N_AB = N_AC`.
* The rows of `ψ_a` are orthogonal with norms `d` and `√2 a`, so `N_A = √2 a d`
  (`negativity_pureState_of_orthogonal`).
* The projector on `(|01⟩ - |10⟩)/√2` is an effect with `Tr(P ρ_AB^{T_A}) = a²/2 - a d`, so
  `N_AB ≥ a d - a²/2` (`neg_le_effect`), and Theorem 1 with `N_AB = N_AC` gives `N_AB ≤ N_A/√2`.
  Hence `1/√2 - a/(2√2 d) ≤ N_AB/N_A ≤ 1/√2`, and the squeeze gives the limit.
* For `0 < α < 2`, `2^{-1/α} < 1/√2`, so for small `a` the ratio `r = N_AB/N_A` has `r^α > 1/2`
  and `N_AB^α + N_AC^α = 2 r^α N_A^α > N_A^α`; for `α ≤ 0` any `a` works, since `N_AB ≤ N_A`.
-/

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E32

/-! ### Two general facts -/

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The projector `|v⟩⟨v|` on a unit vector is an effect: `1 - |v⟩⟨v| ≥ 0`. -/
theorem posSemidef_one_sub_vecMulVec {v : n → ℂ} (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    (1 - vecMulVec v (star v)).PosSemidef := by
  set P := vecMulVec v (star v) with hPdef
  have hsum : ∑ r, star (v r) * v r = 1 := by
    have : ∑ r, star (v r) * v r = ((∑ r, ‖v r‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    rw [this, hv, Complex.ofReal_one]
  have hPP : P * P = P := by
    ext p q
    simp only [hPdef, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
    calc ∑ r, v p * star (v r) * (v r * star (v q))
        = v p * star (v q) * ∑ r, star (v r) * v r := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by ring
      _ = v p * star (v q) := by rw [hsum, mul_one]
  have hPh : Pᴴ = P := by
    ext p q
    simp [hPdef, vecMulVec_apply, mul_comm]
  have h : 1 - P = (1 - P)ᴴ * (1 - P) := by
    rw [conjTranspose_sub, conjTranspose_one, hPh, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

end General

section Family

/-- The rows of `ψ_a` are orthogonal. -/
theorem psiExp_orthogonal (a : ℝ) :
    ∀ k l, k ≠ l → ∑ y, psiExp a (k, y) * star (psiExp a (l, y)) = 0 := by
  intro k l hkl
  fin_cases k <;> fin_cases l
  · exact absurd rfl hkl
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, psiExp]
    simp
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, psiExp]
    simp
  · exact absurd rfl hkl

/-- `ψ_a` is symmetric under the exchange of `B` and `C`. -/
theorem swapBC_psiExp (a : ℝ) : swapBC (psiExp a) = psiExp a := by
  funext x
  obtain ⟨i, j, k⟩ := x
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [swapBC, psiExp]

/-- `ρ_AC = ρ_AB` for `ψ_a`. -/
theorem reducedAC_psiExp (a : ℝ) : reducedAC (psiExp a) = reducedAB (psiExp a) := by
  rw [← reducedAB_swapBC, swapBC_psiExp]

/-- `ψ_a` is a unit vector for `2a² ≤ 1`. -/
theorem sum_norm_sq_psiExp {a : ℝ} (ha : 2 * a ^ 2 ≤ 1) : ∑ x, ‖psiExp a x‖ ^ 2 = 1 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, psiExp]
  simp
  rw [Real.sq_sqrt (by linarith)]
  ring

/-- The row norms of `ψ_a` are `d` and `√2 a`. -/
theorem weight_psiExp {a : ℝ} (ha : 0 ≤ a) :
    weight (psiExp a) 0 = √(1 - 2 * a ^ 2) ∧ weight (psiExp a) 1 = √2 * a := by
  constructor
  · rw [weight]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, psiExp]
    simp
  · rw [weight]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, psiExp]
    simp
    rw [show a ^ 2 + a ^ 2 = 2 * a ^ 2 by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq ha]

/-- `N_A = √2 a d` for `ψ_a`. -/
theorem negativity_pureState_psiExp {a : ℝ} (ha : 0 ≤ a) (ha2 : 2 * a ^ 2 ≤ 1) :
    negativity (pureState (psiExp a)) = √2 * a * √(1 - 2 * a ^ 2) := by
  obtain ⟨w0, w1⟩ := weight_psiExp ha
  rw [negativity_pureState_of_orthogonal _ (psiExp_orthogonal a), Fin.sum_univ_two, w0, w1]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd : √(1 - 2 * a ^ 2) ^ 2 = 1 - 2 * a ^ 2 := Real.sq_sqrt (by linarith)
  linear_combination hd / 2 + a ^ 2 / 2 * h2

/-- The singlet `(|01⟩ - |10⟩)/√2` of two qubits. -/
def vSing : Fin 2 × Fin 2 → ℂ := fun p =>
  if p = (0, 1) then (((√2)⁻¹ : ℝ) : ℂ) else if p = (1, 0) then ((-(√2)⁻¹ : ℝ) : ℂ) else 0

/-- The singlet is a unit vector. -/
theorem sum_norm_sq_vSing : ∑ p, ‖vSing p‖ ^ 2 = 1 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, vSing]
  simp
  norm_num

/-- `Tr(|s⟩⟨s| ρ_AB^{T_A}) = a²/2 - a d` for `ψ_a` and the singlet `s`. -/
theorem trace_vSing_psiExp (a : ℝ) :
    (vecMulVec vSing (star vSing) * partialTranspose (reducedAB (psiExp a))).trace.re =
      a ^ 2 / 2 - a * √(1 - 2 * a ^ 2) := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, partialTranspose,
    reducedAB, pureState, of_apply, Fintype.sum_prod_type, Fin.sum_univ_two, psiExp, vSing,
    Pi.star_apply]
  simp
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination (a ^ 2 - 2 * a * √(1 - 2 * a ^ 2)) / 4 * h2

/-- `N_AB ≥ a d - a²/2` for `ψ_a`, from the singlet effect. -/
theorem negativity_reducedAB_psiExp_ge {a : ℝ} (ha2 : 2 * a ^ 2 ≤ 1) :
    a * √(1 - 2 * a ^ 2) - a ^ 2 / 2 ≤ negativity (reducedAB (psiExp a)) := by
  have hH := isHermitian_partialTranspose (isHermitian_reducedAB (psiExp a))
  have h := neg_le_effect hH (posSemidef_vecMulVec_self_star vSing)
    (posSemidef_one_sub_vecMulVec sum_norm_sq_vSing)
  have htr : (partialTranspose (reducedAB (psiExp a))).trace.re = 1 := by
    rw [trace_partialTranspose, trace_reducedAB,
      trace_pureState_eq_one (sum_norm_sq_psiExp ha2), Complex.one_re]
  rw [trace_vSing_psiExp, htr] at h
  unfold negativity
  linarith

/-- `N_AB ≤ N_A / √2` for `ψ_a`, from Theorem 1 and `N_AB = N_AC`. -/
theorem negativity_reducedAB_psiExp_le {a : ℝ} (ha2 : 2 * a ^ 2 ≤ 1) :
    √2 * negativity (reducedAB (psiExp a)) ≤ negativity (pureState (psiExp a)) := by
  have hu := sum_norm_sq_psiExp ha2
  have hm := negativityMonogamy 2 2 2 (psiExp a) hu
  rw [reducedAC_psiExp] at hm
  obtain ⟨hz, hx, -⟩ := negativity_nonneg_three hu
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx2 : 0 ≤ √2 * negativity (reducedAB (psiExp a)) := by positivity
  nlinarith [sq_nonneg (√2 * negativity (reducedAB (psiExp a)) - negativity (pureState
    (psiExp a)))]

/-- The ratio `N_AB/N_A` lies between `1/√2 - a/(2√2 d)` and `1/√2`. -/
theorem ratio_psiExp_bounds {a : ℝ} (ha : 0 < a) (ha2 : 2 * a ^ 2 < 1) :
    1 / √2 - a / (2 * √2 * √(1 - 2 * a ^ 2)) ≤
        negativity (reducedAB (psiExp a)) / negativity (pureState (psiExp a)) ∧
      negativity (reducedAB (psiExp a)) / negativity (pureState (psiExp a)) ≤ 1 / √2 := by
  have hd : 0 < √(1 - 2 * a ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hs : 0 < √2 := by positivity
  have hz := negativity_pureState_psiExp ha.le ha2.le
  have hzpos : 0 < negativity (pureState (psiExp a)) := by rw [hz]; positivity
  constructor
  · rw [le_div_iff₀ hzpos, hz]
    refine le_trans (le_of_eq ?_) (negativity_reducedAB_psiExp_ge ha2.le)
    set d := √(1 - 2 * a ^ 2)
    field_simp
  · rw [div_le_div_iff₀ hzpos hs, one_mul, mul_comm]
    exact negativity_reducedAB_psiExp_le ha2.le

/-- Eventually, as `a → 0⁺`, `0 < a` and `2a² < 1`. -/
theorem eventually_small : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ 2 * a ^ 2 < 1 := by
  have h1 : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have h2 : ∀ᶠ a : ℝ in 𝓝[>] 0, a < 1 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [h1, h2] with a ha ha'
  exact ⟨ha, by nlinarith⟩

/-- **The ratio limit**: `N_AB/N_A → 1/√2` as `a → 0⁺`. -/
theorem tendsto_ratio_psiExp :
    Tendsto (fun a => negativity (reducedAB (psiExp a)) / negativity (pureState (psiExp a)))
      (𝓝[>] 0) (𝓝 (1 / √2)) := by
  have hd : Tendsto (fun a : ℝ => √(1 - 2 * a ^ 2)) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun a : ℝ => √(1 - 2 * a ^ 2)) := by fun_prop
    simpa using hc.tendsto 0
  have hl : Tendsto (fun a : ℝ => 1 / √2 - a / (2 * √2 * √(1 - 2 * a ^ 2))) (𝓝 0)
      (𝓝 (1 / √2 - 0 / (2 * √2 * 1))) :=
    tendsto_const_nhds.sub (tendsto_id.div (tendsto_const_nhds.mul hd) (by positivity))
  rw [zero_div, sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl.mono_left nhdsWithin_le_nhds)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_small] with a ha
    exact (ratio_psiExp_bounds ha.1 ha.2).1
  · filter_upwards [eventually_small] with a ha
    exact (ratio_psiExp_bounds ha.1 ha.2).2

/-- **The family** (Lyu, after Theorem 1): `ψ_a` is a unit vector with `N_AB = N_AC`, and
`N_AB/N_A → 1/√2` as `a → 0⁺`. -/
theorem exponentFamily : ExponentFamily :=
  ⟨fun _ _ ha2 => ⟨sum_norm_sq_psiExp ha2.le, by rw [reducedAC_psiExp]⟩, tendsto_ratio_psiExp⟩

end Family

section Exponent

/-- `1/√2 = 2^{-1/2}`. -/
theorem one_div_sqrt_two_eq : 1 / √2 = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]

/-- **The exponent `2` is sharp** (Lyu, after Theorem 1): for every `α < 2` some three-qubit state
has `N_AB^α + N_AC^α > N_A^α`. -/
theorem exponentSharp : ExponentSharp := by
  intro α hα
  rcases le_or_gt α 0 with h0 | h0
  · -- `α ≤ 0`: take `a = 1/2`; then `0 < N_AB ≤ N_A`, so `N_AB^α ≥ N_A^α > 0`.
    have ha2 : 2 * (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
    obtain ⟨hlo, hhi⟩ := ratio_psiExp_bounds (a := 1 / 2) (by norm_num) ha2
    have hz := negativity_pureState_psiExp (a := 1 / 2) (by norm_num) ha2.le
    have hd : √(1 - 2 * (1 / 2 : ℝ) ^ 2) = √2⁻¹ := by norm_num
    have hzpos : 0 < negativity (pureState (psiExp (1 / 2))) := by rw [hz]; positivity
    have hxlow := negativity_reducedAB_psiExp_ge (a := 1 / 2) ha2.le
    have hs2 : (1 / 2 : ℝ) < √2⁻¹ := by
      rw [Real.sqrt_inv, lt_inv_comm₀ (by norm_num) (by positivity)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hxpos : 0 < negativity (reducedAB (psiExp (1 / 2))) := by
      refine lt_of_lt_of_le ?_ hxlow
      rw [hd]
      nlinarith
    have hs : 1 / √2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact Real.one_le_sqrt.2 (by norm_num)
    have hxz : negativity (reducedAB (psiExp (1 / 2))) ≤ negativity (pureState (psiExp (1 / 2))) :=
      by
      have := (div_le_iff₀ hzpos).1 (hhi.trans hs)
      linarith
    refine ⟨psiExp (1 / 2), sum_norm_sq_psiExp ha2.le, ?_⟩
    rw [reducedAC_psiExp]
    have h1 := Real.rpow_le_rpow_of_nonpos hxpos hxz h0
    have h2 := Real.rpow_pos_of_pos hzpos α
    linarith
  · -- `0 < α < 2`: the threshold `c = 2^{-1/α}` is below `1/√2`.
    set c : ℝ := (2 : ℝ) ^ (-(1 / α))
    have hc0 : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
    have hcα : c ^ α = 1 / 2 := by
      rw [← Real.rpow_mul (by norm_num), show -(1 / α) * α = -1 by field_simp,
        Real.rpow_neg_one, one_div]
    have hclt : c < 1 / √2 := by
      rw [one_div_sqrt_two_eq]
      refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
      rw [neg_lt_neg_iff, div_lt_div_iff₀ (by norm_num) h0]
      linarith
    obtain ⟨a, ha, hr⟩ := ((eventually_small).and
      (tendsto_ratio_psiExp.eventually_const_lt hclt)).exists
    obtain ⟨ha0, ha2⟩ := ha
    set x := negativity (reducedAB (psiExp a))
    set z := negativity (pureState (psiExp a))
    have hz : 0 < z := by
      simp only [z]
      rw [negativity_pureState_psiExp ha0.le ha2.le]
      have : 0 < √(1 - 2 * a ^ 2) := Real.sqrt_pos.2 (by linarith)
      positivity
    have hx : x = x / z * z := by field_simp
    have hr0 : 0 ≤ x / z := hc0.le.trans hr.le
    refine ⟨psiExp a, sum_norm_sq_psiExp ha2.le, ?_⟩
    rw [reducedAC_psiExp]
    have h1 : c ^ α < (x / z) ^ α := Real.rpow_lt_rpow hc0.le hr h0
    have h2 : x ^ α = (x / z) ^ α * z ^ α := by
      conv_lhs => rw [hx]
      exact Real.mul_rpow hr0 hz.le
    have h3 := Real.rpow_pos_of_pos hz α
    rw [h2]
    nlinarith

/-- **`α ≥ 2`** (Lyu, after Theorem 1): `N_AB^α + N_AC^α ≤ N_A^α`, from Theorem 1 and `N_AB, N_AC ≤
N_A`. -/
theorem exponentAboveTwo : ExponentAboveTwo := by
  intro α hα dA dB dC ψ hψ
  have hm := negativityMonogamy dA dB dC ψ hψ
  obtain ⟨hz, hx, hy⟩ := negativity_nonneg_three hψ
  set x := negativity (reducedAB ψ)
  set y := negativity (reducedAC ψ)
  set z := negativity (pureState ψ)
  have hxz : x ≤ z := by nlinarith
  have hyz : y ≤ z := by nlinarith
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ z → t ^ α ≤ t ^ 2 * z ^ (α - 2) := by
    intro t ht htz
    rw [show α = 2 + (α - 2) by ring, Real.rpow_add' ht (by linarith), Real.rpow_two,
      show 2 + (α - 2) - 2 = α - 2 by ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht htz (by linarith)) (sq_nonneg t)
  have hzα : z ^ α = z ^ 2 * z ^ (α - 2) := by
    rw [show α = 2 + (α - 2) by ring, Real.rpow_add' hz (by linarith), Real.rpow_two,
      show 2 + (α - 2) - 2 = α - 2 by ring]
  have hzp : 0 ≤ z ^ (α - 2) := Real.rpow_nonneg hz _
  calc x ^ α + y ^ α ≤ x ^ 2 * z ^ (α - 2) + y ^ 2 * z ^ (α - 2) :=
        add_le_add (key x hx hxz) (key y hy hyz)
    _ = (x ^ 2 + y ^ 2) * z ^ (α - 2) := by ring
    _ ≤ z ^ 2 * z ^ (α - 2) := mul_le_mul_of_nonneg_right hm hzp
    _ = z ^ α := hzα.symm

/-- **The best linear relation** (Lyu, after Theorem 1): `N_AB + N_AC ≤ √2 N_A`, with the constant
`√2` attained as `a → 0⁺` along `ψ_a`. -/
theorem linearRelation : LinearRelation := by
  refine ⟨fun dA dB dC ψ hψ => ?_, ?_⟩
  · have hm := negativityMonogamy dA dB dC ψ hψ
    obtain ⟨hz, hx, hy⟩ := negativity_nonneg_three hψ
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs : 0 ≤ √2 * negativity (pureState ψ) := by positivity
    nlinarith [sq_nonneg (negativity (reducedAB ψ) - negativity (reducedAC ψ)),
      sq_nonneg (negativity (reducedAB ψ) + negativity (reducedAC ψ) -
        √2 * negativity (pureState ψ))]
  · have h := tendsto_ratio_psiExp.const_mul 2
    have e : (2 : ℝ) * (1 / √2) = √2 := by
      field_simp
      rw [Real.sq_sqrt (by norm_num)]
    rw [e] at h
    refine h.congr fun a => ?_
    rw [reducedAC_psiExp]
    ring

end Exponent

end E32
