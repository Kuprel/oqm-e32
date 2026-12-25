module

public import E32.MoreEquality

/-!
# OQM E32, further claims: the residual tangle and the negativity three-tangle

Lyu (arXiv:2611.40361v2, "Conclusion"): the residual `π_A = N_A² - N_AB² - N_AC²` is nonnegative
and vanishes exactly in the equality cases (`residualTangle`, from Theorem 1 and
`equalityCases`); the three-tangle `π = (π_A + π_B + π_C)/3` of Ou and Fan is nonnegative and
vanishes exactly on products across one of the cuts `A|BC`, `B|AC`, `C|AB` (`threeTangle_spec`).

* `π = 0` forces `π_A = π_B = π_C = 0`. Each vanishing residual says that one of the two shares
  of that party is zero and the other carries all its negativity. As `N_AB = N_BA`,
  `N_AC = N_CA`, `N_BC = N_CB` (`negativity_swapParties`), a case check shows that one of
  `N_A`, `N_B`, `N_C` vanishes, so the state is a product across that cut
  (`isProductA_of_negativity_eq_zero`).
* A product across one cut is, for each of the three parties, a trivial instance of the split
  form (`splitsB_of_left`, `splitsB_of_right`, `splitsC_of_right`), so all three residuals vanish.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace E32

section Swap

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Exchanging the two parties of a bipartite matrix. -/
def swapParties (ρ : Matrix (X × Y) (X × Y) ℂ) : Matrix (Y × X) (Y × X) ℂ :=
  ρ.submatrix Prod.swap Prod.swap

/-- The negativity does not depend on which party is transposed: `N(Y|X) = N(X|Y)`. -/
theorem negativity_swapParties (ρ : Matrix (X × Y) (X × Y) ℂ) :
    negativity (swapParties ρ) = negativity ρ := by
  have h : partialTranspose (swapParties ρ) =
      ((partialTranspose ρ)ᵀ).submatrix (Equiv.prodComm Y X) (Equiv.prodComm Y X) := by
    ext p q
    rfl
  unfold negativity
  rw [h, traceNorm_submatrix_equiv, traceNorm_transpose]

end Swap

section Focus

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
/-- `ρ_BA` of `ψ` is `ρ_AB` with the parties exchanged. -/
theorem reducedAB_focusB (ψ : A × B × C → ℂ) :
    reducedAB (focusB ψ) = swapParties (reducedAB ψ) := by
  ext p q
  rfl

omit [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
/-- `ρ_CA` of `ψ` is `ρ_AC` with the parties exchanged. -/
theorem reducedAB_focusC (ψ : A × B × C → ℂ) :
    reducedAB (focusC ψ) = swapParties (reducedAC ψ) := by
  ext p q
  rfl

omit [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
/-- `ρ_CB` of `ψ` is `ρ_BC` with the parties exchanged. -/
theorem reducedAC_focusC (ψ : A × B × C → ℂ) :
    reducedAC (focusC ψ) = swapParties (reducedAC (focusB ψ)) := by
  ext p q
  rfl

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
/-- Relabelling the parties keeps the norm. -/
theorem sum_norm_sq_focusB (ψ : A × B × C → ℂ) :
    ∑ x, ‖focusB ψ x‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 :=
  Fintype.sum_equiv
    { toFun := fun x => (x.2.1, x.1, x.2.2), invFun := fun x => (x.2.1, x.1, x.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl } _ _ fun _ => rfl

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
/-- Relabelling the parties keeps the norm. -/
theorem sum_norm_sq_focusC (ψ : A × B × C → ℂ) :
    ∑ x, ‖focusC ψ x‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 :=
  Fintype.sum_equiv
    { toFun := fun x => (x.2.1, x.2.2, x.1), invFun := fun x => (x.2.2, x.1, x.2.1),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl } _ _ fun _ => rfl

end Focus

section Trivial

/-- A product of two vectors of norm one up to scaling can be written with factors of norm one. -/
theorem exists_normalized {X Y : Type*} [Fintype X] [Fintype Y] (f : X → ℂ) (g : Y → ℂ)
    (h : ∑ x, ∑ y, ‖f x * g y‖ ^ 2 = 1) :
    ∃ (f' : X → ℂ) (g' : Y → ℂ), ∑ x, ‖f' x‖ ^ 2 = 1 ∧ ∑ y, ‖g' y‖ ^ 2 = 1 ∧
      ∀ x y, f x * g y = f' x * g' y := by
  set nf := ∑ x, ‖f x‖ ^ 2
  set ng := ∑ y, ‖g y‖ ^ 2
  have hfg : nf * ng = 1 := by
    rw [← h, Finset.sum_mul_sum]
    simp only [norm_mul, mul_pow]
  have hnf0 : nf ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hfg
    exact zero_ne_one hfg
  have hnf : 0 < nf :=
    lt_of_le_of_ne (Finset.sum_nonneg fun x _ => sq_nonneg ‖f x‖) (Ne.symm hnf0)
  have hs : 0 < √nf := Real.sqrt_pos.2 hnf
  refine ⟨fun x => ((√nf)⁻¹ : ℝ) * f x, fun y => (√nf : ℂ) * g y, ?_, ?_, fun x y => ?_⟩
  · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
    rw [inv_pow, Real.sq_sqrt hnf.le, inv_mul_cancel₀ hnf.ne']
  · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
    rw [Real.sq_sqrt hnf.le, hfg]
  · have : ((√nf)⁻¹ : ℝ) * (√nf : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne', Complex.ofReal_one]
    calc f x * g y = (((√nf)⁻¹ : ℝ) * (√nf : ℂ)) * (f x * g y) := by rw [this, one_mul]
      _ = _ := by push_cast; ring

variable {dX dY dZ : ℕ}

/-- **Trivial split, `B₁` trivial**: `χ(x, y, z) = f(x) g(y, z)` is of the form `SplitsB`. -/
theorem splitsB_of_left (χ : Fin dX × Fin dY × Fin dZ → ℂ) (hχ : ∑ x, ‖χ x‖ ^ 2 = 1)
    (f : Fin dX → ℂ) (g : Fin dY × Fin dZ → ℂ) (h : ∀ x y z, χ (x, y, z) = f x * g (y, z)) :
    SplitsB χ := by
  obtain ⟨f', g', hf, hg, hfg⟩ := exists_normalized f g (by
    rw [← hχ]
    simp only [Fintype.sum_prod_type, h])
  refine ⟨1, dY, fun kl => kl.2, fun a b h' => Prod.ext (Subsingleton.elim _ _) h', 1,
    one_mem _, fun xk => f' xk.1, g', ?_, hg, fun x y z => ?_⟩
  · rw [Fintype.sum_prod_type]
    simpa using hf
  · rw [h, hfg]
    simp [Matrix.one_apply]

/-- **Trivial split, `B₂` trivial**: `χ(x, y, z) = f(x, y) g(z)` is of the form `SplitsB`. -/
theorem splitsB_of_right (χ : Fin dX × Fin dY × Fin dZ → ℂ) (hχ : ∑ x, ‖χ x‖ ^ 2 = 1)
    (f : Fin dX × Fin dY → ℂ) (g : Fin dZ → ℂ) (h : ∀ x y z, χ (x, y, z) = f (x, y) * g z) :
    SplitsB χ := by
  obtain ⟨f', g', hf, hg, hfg⟩ := exists_normalized f g (by
    rw [← hχ]
    simp only [Fintype.sum_prod_type, h])
  refine ⟨dY, 1, fun kl => kl.1, fun a b h' => Prod.ext h' (Subsingleton.elim _ _), 1,
    one_mem _, f', fun lz => g' lz.2, hf, ?_, fun x y z => ?_⟩
  · rw [Fintype.sum_prod_type]
    simpa using hg
  · rw [h, hfg]
    simp [Matrix.one_apply]

/-- **Trivial split of `C`**: `χ(x, y, z) = f(x, z) g(y)` is of the form `SplitsC`. -/
theorem splitsC_of_right (χ : Fin dX × Fin dY × Fin dZ → ℂ) (hχ : ∑ x, ‖χ x‖ ^ 2 = 1)
    (f : Fin dX × Fin dZ → ℂ) (g : Fin dY → ℂ) (h : ∀ x y z, χ (x, y, z) = f (x, z) * g y) :
    SplitsC χ :=
  (splitsB_swapBC_iff χ).1 (splitsB_of_right (swapBC χ) (by rw [sum_norm_sq_swapBC]; exact hχ)
    f g fun x z y => h x y z)

end Trivial

/-- The residual is nonnegative and vanishes exactly in the equality cases. -/
theorem residual_spec {dA dB dC : ℕ} (ψ : Fin dA × Fin dB × Fin dC → ℂ)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    0 ≤ residualA ψ ∧ (residualA ψ = 0 ↔ SplitsB ψ ∨ SplitsC ψ) := by
  have h1 := negativityMonogamy dA dB dC ψ hψ
  refine ⟨by unfold residualA; linarith, ?_⟩
  rw [← equalityCases dA dB dC ψ hψ]
  unfold residualA
  constructor <;> intro h <;> linarith

/-- **OQM E32, residual tangle** (Lyu, "Conclusion"): `π_A = N_A² - N_AB² - N_AC² ≥ 0`, with
equality exactly when `ψ = Ψ_{AB₁} ⊗ Ψ_{B₂C}` or `ψ = Ψ_{AC₁} ⊗ Ψ_{C₂B}`. -/
theorem residualTangle : ResidualTangle := fun _ _ _ ψ hψ => residual_spec ψ hψ

/-- A vanishing residual: one share is zero and the other carries all of `N_A`. -/
theorem shares_of_residual_eq_zero {dA dB dC : ℕ} {ψ : Fin dA × Fin dB × Fin dC → ℂ}
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (h : residualA ψ = 0) :
    (negativity (reducedAC ψ) = 0 ∧ negativity (reducedAB ψ) = negativity (pureState ψ)) ∨
      (negativity (reducedAB ψ) = 0 ∧ negativity (reducedAC ψ) = negativity (pureState ψ)) := by
  rcases (residual_spec ψ hψ).2.1 h with h' | h'
  · exact Or.inl (negativities_of_splitsB h')
  · exact Or.inr (negativities_of_splitsC h')

/-- **OQM E32, negativity three-tangle** (Lyu, "Conclusion"): `π = (π_A + π_B + π_C)/3 ≥ 0`, and
`π = 0` exactly when `ψ` is a product across `A|BC`, `B|AC` or `C|AB`. -/
theorem threeTangle_spec : ThreeTangle := by
  intro dA dB dC ψ hψ
  have hψB : ∑ x, ‖focusB ψ x‖ ^ 2 = 1 := by rw [sum_norm_sq_focusB]; exact hψ
  have hψC : ∑ x, ‖focusC ψ x‖ ^ 2 = 1 := by rw [sum_norm_sq_focusC]; exact hψ
  obtain ⟨hA0, hA⟩ := residual_spec ψ hψ
  obtain ⟨hB0, hB⟩ := residual_spec (focusB ψ) hψB
  obtain ⟨hC0, hC⟩ := residual_spec (focusC ψ) hψC
  refine ⟨by unfold threeTangle; positivity, ⟨fun h => ?_, fun h => ?_⟩⟩
  · -- all three residuals vanish, so one of `N_A`, `N_B`, `N_C` is zero
    have h3 : residualA ψ + residualA (focusB ψ) + residualA (focusC ψ) = 0 := by
      unfold threeTangle at h
      linarith
    have eA : residualA ψ = 0 := by linarith
    have eB : residualA (focusB ψ) = 0 := by linarith
    have eC : residualA (focusC ψ) = 0 := by linarith
    have sA := shares_of_residual_eq_zero hψ eA
    have sB := shares_of_residual_eq_zero hψB eB
    have sC := shares_of_residual_eq_zero hψC eC
    rw [reducedAB_focusB, negativity_swapParties] at sB
    rw [reducedAB_focusC, reducedAC_focusC, negativity_swapParties, negativity_swapParties] at sC
    have key : negativity (pureState ψ) = 0 ∨ negativity (pureState (focusB ψ)) = 0 ∨
        negativity (pureState (focusC ψ)) = 0 := by
      rcases sA with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases sB with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
        rcases sC with ⟨c1, c2⟩ | ⟨c1, c2⟩
      all_goals first
        | exact Or.inl (by linarith)
        | exact Or.inr (Or.inl (by linarith))
        | exact Or.inr (Or.inr (by linarith))
    rcases key with k | k | k
    · exact Or.inl (isProductA_of_negativity_eq_zero hψ k)
    · obtain ⟨β, φ, hβ⟩ := isProductA_of_negativity_eq_zero hψB k
      exact Or.inr (Or.inl ⟨β, φ, fun a b c => hβ b a c⟩)
    · obtain ⟨γ, φ, hγ⟩ := isProductA_of_negativity_eq_zero hψC k
      exact Or.inr (Or.inr ⟨γ, φ, fun a b c => hγ c a b⟩)
  · -- a product across one cut is a trivial split for every party
    have zA : residualA ψ = 0 ∧ residualA (focusB ψ) = 0 ∧ residualA (focusC ψ) = 0 := by
      rcases h with ⟨α, φ, hp⟩ | ⟨β, φ, hp⟩ | ⟨γ, φ, hp⟩
      · exact ⟨hA.2 (Or.inl (splitsB_of_left ψ hψ α φ hp)),
          hB.2 (Or.inr (splitsC_of_right _ hψB φ α fun b a c => by
            simp only [focusB]; rw [hp, mul_comm])),
          hC.2 (Or.inr (splitsC_of_right _ hψC (fun cb => φ (cb.2, cb.1)) α fun c a b => by
            simp only [focusC]; rw [hp, mul_comm]))⟩
      · exact ⟨hA.2 (Or.inr (splitsC_of_right ψ hψ φ β fun a b c => by rw [hp, mul_comm])),
          hB.2 (Or.inl (splitsB_of_left _ hψB β φ fun b a c => by simp only [focusB]; rw [hp])),
          hC.2 (Or.inl (splitsB_of_right _ hψC (fun ca => φ (ca.2, ca.1)) β fun c a b => by
            simp only [focusC]; rw [hp, mul_comm]))⟩
      · exact ⟨hA.2 (Or.inl (splitsB_of_right ψ hψ φ γ fun a b c => by rw [hp, mul_comm])),
          hB.2 (Or.inl (splitsB_of_right _ hψB (fun ba => φ (ba.2, ba.1)) γ fun b a c => by
            simp only [focusB]; rw [hp, mul_comm])),
          hC.2 (Or.inl (splitsB_of_left _ hψC γ φ fun c a b => by simp only [focusC]; rw [hp]))⟩
    unfold threeTangle
    rw [zA.1, zA.2.1, zA.2.2]
    norm_num

end E32
