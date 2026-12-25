module

public import E32.MoreBasic

/-!
# OQM E32, further claims: the split states attain equality

Let `ψ = (1 ⊗ J ⊗ 1)(Ψ₁ ⊗ Ψ₂)`, where `Ψ₁` is a unit vector on `A × K`, `Ψ₂` a unit vector on
`L × C` and `J : C^{K × L} → C^B` an isometry. This is the form `ψ = Ψ_{AB₁} ⊗ Ψ_{B₂C}` of the
equality cases of Lyu (arXiv:2611.40361v2, paragraph "Equality"), with `B₁ = K`, `B₂ = L`. We show
`N_AC = 0` and `N_AB = N_A` (`negativities_applyB_tensor`), hence equality in Theorem 1
(`negativities_of_splitsB`).

The proof: `|ψ⟩⟨ψ|` and `ρ_AB` are conjugates of the corresponding matrices for `Ψ₁ ⊗ Ψ₂` by the
isometries `1 ⊗ J ⊗ 1` and `1 ⊗ J`, which do not change the negativity
(`negativity_one_kron_conj`), and `ρ_AC` does not change at all. For `Ψ₁ ⊗ Ψ₂` the partial
transposes are, up to relabelling, Kronecker products: `Ψ₁^{T_A} ⊗ |Ψ₂⟩⟨Ψ₂|` for `|ψ⟩⟨ψ|`,
`Ψ₁^{T_A} ⊗ ρ_{B₂}` for `ρ_AB` and `ρ_Aᵀ ⊗ ρ_C` for `ρ_AC`. The trace norm is multiplicative on
Kronecker products and equals the trace on positive matrices, so the first two have trace norm
`‖Ψ₁^{T_A}‖₁` and the third has trace norm `1`.
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E32

section Gram

variable {X Z : Type*} [Fintype X] [Fintype Z] [DecidableEq X]

/-- `‖G Gᴴ‖₁ = ∑ |G|²`. -/
theorem traceNorm_mul_conjTranspose_self (G : Matrix X Z ℂ) :
    traceNorm (G * Gᴴ) = ∑ x, ∑ z, ‖G x z‖ ^ 2 := by
  rw [traceNorm_posSemidef (posSemidef_self_mul_conjTranspose G)]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, RCLike.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_sum, Complex.ofReal_re]

end Gram

section Apply

variable {A B C M : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype M]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq M]

/-- Apply the matrix `J : M → B` to the second party of a vector on `A × M × C`. -/
def applyB (J : Matrix B M ℂ) (χ : A × M × C → ℂ) : A × B × C → ℂ :=
  fun x => ∑ z, J x.2.1 z * χ (x.1, z, x.2.2)

omit [Fintype B] [DecidableEq B] [DecidableEq M] in
/-- `|Jχ⟩⟨Jχ| = (1 ⊗ J ⊗ 1) |χ⟩⟨χ| (1 ⊗ J ⊗ 1)ᴴ`. -/
theorem pureState_applyB (J : Matrix B M ℂ) (χ : A × M × C → ℂ) :
    pureState (applyB J χ) =
      ((1 : Matrix A A ℂ) ⊗ₖ (J ⊗ₖ (1 : Matrix C C ℂ))) * pureState χ *
        ((1 : Matrix A A ℂ) ⊗ₖ (J ⊗ₖ (1 : Matrix C C ℂ))ᴴ) := by
  rw [conjTranspose_kronecker, conjTranspose_one]
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  rw [one_kron_mul_mul_apply]
  simp only [pureState, applyB, of_apply, Fintype.sum_prod_type, kronecker_apply,
    conjTranspose_apply, Matrix.one_apply, star_sum, star_mul', Finset.sum_mul_sum]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  ring

omit [Fintype B] [DecidableEq B] [DecidableEq C] [DecidableEq M] in
/-- `ρ_AB(Jχ) = (1 ⊗ J) ρ_AB(χ) (1 ⊗ J)ᴴ`. -/
theorem reducedAB_applyB (J : Matrix B M ℂ) (χ : A × M × C → ℂ) :
    reducedAB (applyB J χ) =
      ((1 : Matrix A A ℂ) ⊗ₖ J) * reducedAB χ * ((1 : Matrix A A ℂ) ⊗ₖ Jᴴ) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [one_kron_mul_mul_apply]
  simp only [reducedAB, pureState, applyB, of_apply, conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  calc _ = ∑ x', ∑ x, ∑ c, J b x * χ (a, x, c) * (star (J b' x') * star (χ (a', x', c))) :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun x' _ => Finset.sum_comm)
    _ = ∑ x, ∑ x', ∑ c, J b x * χ (a, x, c) * (star (J b' x') * star (χ (a', x', c))) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ =>
        Finset.sum_congr rfl fun c _ => by ring

omit [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
/-- `ρ_AC(Jχ) = ρ_AC(χ)` for an isometry `J`. -/
theorem reducedAC_applyB {J : Matrix B M ℂ} (hJ : Jᴴ * J = 1) (χ : A × M × C → ℂ) :
    reducedAC (applyB J χ) = reducedAC χ := by
  ext ⟨a, c⟩ ⟨a', c'⟩
  have hJ' : ∀ x x', ∑ b, star (J b x') * J b x = if x' = x then 1 else 0 := by
    intro x x'
    have h := congrFun (congrFun hJ x') x
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa only [conjTranspose_apply] using h
  simp only [reducedAC, pureState, applyB, of_apply, star_sum, star_mul', Finset.sum_mul_sum]
  calc ∑ b, ∑ x, ∑ x', J b x * χ (a, x, c) * (star (J b x') * star (χ (a', x', c')))
      = ∑ x, ∑ x', (∑ b, star (J b x') * J b x) * (χ (a, x, c) * star (χ (a', x', c'))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ x, χ (a, x, c) * star (χ (a', x, c')) := by
        simp only [hJ', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Conjugation by `1 ⊗ J ⊗ 1` for an isometry `J` keeps `N_A`, and by `1 ⊗ J` keeps `N_AB`. -/
theorem negativities_applyB {J : Matrix B M ℂ} (hJ : Jᴴ * J = 1) (χ : A × M × C → ℂ) :
    negativity (pureState (applyB J χ)) = negativity (pureState χ) ∧
      negativity (reducedAB (applyB J χ)) = negativity (reducedAB χ) ∧
      negativity (reducedAC (applyB J χ)) = negativity (reducedAC χ) := by
  have hJ1 : (J ⊗ₖ (1 : Matrix C C ℂ))ᴴ * (J ⊗ₖ (1 : Matrix C C ℂ)) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hJ, Matrix.one_mul,
      one_kronecker_one]
  have hc1 : (1 : Matrix A A ℂ) ⊗ₖ (J ⊗ₖ (1 : Matrix C C ℂ))ᴴ =
      ((1 : Matrix A A ℂ) ⊗ₖ (J ⊗ₖ (1 : Matrix C C ℂ)))ᴴ := by
    rw [conjTranspose_kronecker (1 : Matrix A A ℂ), conjTranspose_one]
  have hc2 : (1 : Matrix A A ℂ) ⊗ₖ Jᴴ = ((1 : Matrix A A ℂ) ⊗ₖ J)ᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [pureState_applyB, hc1]
    exact negativity_one_kron_conj hJ1 _
  · rw [reducedAB_applyB, hc2]
    exact negativity_one_kron_conj hJ _
  · rw [reducedAC_applyB hJ]

end Apply

section Tensor

variable {A C K L : Type*} [Fintype A] [Fintype C] [Fintype K] [Fintype L]
  [DecidableEq A] [DecidableEq C] [DecidableEq K] [DecidableEq L]

/-- `Ψ₁ ⊗ Ψ₂` as a vector on `A × (K × L) × C`. -/
def tensorSplit (Ψ₁ : A × K → ℂ) (Ψ₂ : L × C → ℂ) : A × (K × L) × C → ℂ :=
  fun x => Ψ₁ (x.1, x.2.1.1) * Ψ₂ (x.2.1.2, x.2.2)

/-- `|Ψ₁⟩⟨Ψ₁|` on `A × K`. -/
def pure2 (Ψ₁ : A × K → ℂ) : Matrix (A × K) (A × K) ℂ := of fun p q => Ψ₁ p * star (Ψ₁ q)

/-- The relabelling `A × (K × L) × C ≃ (A × K) × (L × C)`. -/
def relabel3 : A × (K × L) × C ≃ (A × K) × (L × C) where
  toFun x := ((x.1, x.2.1.1), (x.2.1.2, x.2.2))
  invFun y := (y.1.1, (y.1.2, y.2.1), y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The relabelling `A × (K × L) ≃ (A × K) × L`. -/
def relabel2 : A × (K × L) ≃ (A × K) × L where
  toFun x := ((x.1, x.2.1), x.2.2)
  invFun y := (y.1.1, (y.1.2, y.2))
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq A] [DecidableEq C] [DecidableEq K] [DecidableEq L] in
/-- The norm of `Ψ₁ ⊗ Ψ₂`. -/
theorem sum_norm_sq_tensorSplit (Ψ₁ : A × K → ℂ) (Ψ₂ : L × C → ℂ) :
    ∑ x, ‖tensorSplit Ψ₁ Ψ₂ x‖ ^ 2 = (∑ x, ‖Ψ₁ x‖ ^ 2) * ∑ y, ‖Ψ₂ y‖ ^ 2 := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv relabel3 _ _ fun x => by
    simp only [tensorSplit, relabel3, Equiv.coe_fn_mk, norm_mul, mul_pow]

/-- The trace norms of the three partial transposes of `Ψ₁ ⊗ Ψ₂`. -/
theorem traceNorms_tensorSplit (Ψ₁ : A × K → ℂ) (Ψ₂ : L × C → ℂ)
    (h1 : ∑ x, ‖Ψ₁ x‖ ^ 2 = 1) (h2 : ∑ y, ‖Ψ₂ y‖ ^ 2 = 1) :
    traceNorm (partialTranspose (pureState (tensorSplit Ψ₁ Ψ₂))) =
        traceNorm (partialTranspose (pure2 Ψ₁)) ∧
      traceNorm (partialTranspose (reducedAB (tensorSplit Ψ₁ Ψ₂))) =
        traceNorm (partialTranspose (pure2 Ψ₁)) ∧
      traceNorm (partialTranspose (reducedAC (tensorSplit Ψ₁ Ψ₂))) = 1 := by
  let G : Matrix L C ℂ := of fun l c => Ψ₂ (l, c)
  let H : Matrix A K ℂ := of fun a k => Ψ₁ (a, k)
  have hG : ∑ l, ∑ c, ‖G l c‖ ^ 2 = 1 := by
    rw [← h2, Fintype.sum_prod_type]
    rfl
  have hGt : ∑ c, ∑ l, ‖Gᵀ c l‖ ^ 2 = 1 := by
    rw [Finset.sum_comm]
    exact hG
  have hH : ∑ a, ∑ k, ‖H a k‖ ^ 2 = 1 := by
    rw [← h1, Fintype.sum_prod_type]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · have e : partialTranspose (pureState (tensorSplit Ψ₁ Ψ₂)) =
        (partialTranspose (pure2 Ψ₁) ⊗ₖ vecMulVec Ψ₂ (star Ψ₂)).submatrix relabel3 relabel3 := by
      ext ⟨a, ⟨k, l⟩, c⟩ ⟨a', ⟨k', l'⟩, c'⟩
      simp only [partialTranspose, pureState, pure2, tensorSplit, relabel3, of_apply,
        submatrix_apply, Equiv.coe_fn_mk, kronecker_apply, vecMulVec_apply, Pi.star_apply,
        star_mul']
      ring
    rw [e, traceNorm_submatrix_equiv, traceNorm_kronecker, traceNorm_vecMulVec]
    simp only [Pi.star_apply, norm_star]
    rw [h2, Real.sqrt_one, mul_one, mul_one]
  · have e : partialTranspose (reducedAB (tensorSplit Ψ₁ Ψ₂)) =
        (partialTranspose (pure2 Ψ₁) ⊗ₖ (G * Gᴴ)).submatrix relabel2 relabel2 := by
      ext ⟨a, ⟨k, l⟩⟩ ⟨a', ⟨k', l'⟩⟩
      simp only [partialTranspose, reducedAB, pureState, pure2, tensorSplit, relabel2, of_apply,
        submatrix_apply, Equiv.coe_fn_mk, kronecker_apply, Matrix.mul_apply, conjTranspose_apply,
        star_mul', Finset.mul_sum, G]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [e, traceNorm_submatrix_equiv, traceNorm_kronecker, traceNorm_mul_conjTranspose_self, hG,
      mul_one]
  · have e : partialTranspose (reducedAC (tensorSplit Ψ₁ Ψ₂)) =
        (H * Hᴴ)ᵀ ⊗ₖ (Gᵀ * Gᵀᴴ) := by
      ext ⟨a, c⟩ ⟨a', c'⟩
      simp only [partialTranspose, reducedAC, pureState, tensorSplit, of_apply, kronecker_apply,
        transpose_apply, Matrix.mul_apply, conjTranspose_apply, star_mul', Fintype.sum_prod_type,
        Finset.sum_mul_sum, G, H]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [e, traceNorm_kronecker, traceNorm_transpose, traceNorm_mul_conjTranspose_self,
      traceNorm_mul_conjTranspose_self, hH, hGt, mul_one]

end Tensor

section Split

variable {A B C K L : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype K] [Fintype L]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq K] [DecidableEq L]

/-- **The split states attain equality.** If `ψ(a, b, c) = ∑_{k,l} J_{b,(k,l)} Ψ₁(a, k) Ψ₂(l, c)`
for unit vectors `Ψ₁`, `Ψ₂` and an isometry `J`, then `N_AC = 0` and `N_AB = N_A`. -/
theorem negativities_applyB_tensor {J : Matrix B (K × L) ℂ} (hJ : Jᴴ * J = 1)
    (Ψ₁ : A × K → ℂ) (Ψ₂ : L × C → ℂ) (h1 : ∑ x, ‖Ψ₁ x‖ ^ 2 = 1) (h2 : ∑ y, ‖Ψ₂ y‖ ^ 2 = 1) :
    negativity (reducedAC (applyB J (tensorSplit Ψ₁ Ψ₂))) = 0 ∧
      negativity (reducedAB (applyB J (tensorSplit Ψ₁ Ψ₂))) =
        negativity (pureState (applyB J (tensorSplit Ψ₁ Ψ₂))) := by
  obtain ⟨e1, e2, e3⟩ := negativities_applyB hJ (tensorSplit Ψ₁ Ψ₂)
  obtain ⟨t1, t2, t3⟩ := traceNorms_tensorSplit Ψ₁ Ψ₂ h1 h2
  rw [e1, e2, e3]
  unfold negativity
  rw [t1, t2, t3]
  exact ⟨by ring, rfl⟩

end Split

/-- **`SplitsB` gives equality**: `N_AC = 0` and `N_AB = N_A`. The local unitary `U` and the
injective `e` make `J_{b,(k,l)} = U_{b, e(k,l)}` an isometry. -/
theorem negativities_of_splitsB {dA dB dC : ℕ} {ψ : Fin dA × Fin dB × Fin dC → ℂ}
    (h : SplitsB ψ) :
    negativity (reducedAC ψ) = 0 ∧ negativity (reducedAB ψ) = negativity (pureState ψ) := by
  obtain ⟨m, n, e, he, U, hU, Ψ₁, Ψ₂, h1, h2, hψ⟩ := h
  let J : Matrix (Fin dB) (Fin m × Fin n) ℂ := of fun b x => U b (e x)
  have hJ : Jᴴ * J = 1 := by
    have hUU : Uᴴ * U = 1 := by
      rw [← star_eq_conjTranspose]
      exact mem_unitaryGroup_iff'.1 hU
    ext x y
    have h := congrFun (congrFun hUU (e x)) (e y)
    rw [Matrix.mul_apply] at h ⊢
    simp only [conjTranspose_apply, of_apply, J] at h ⊢
    rw [h, Matrix.one_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy, he.ne hxy]
  have hψ' : ψ = applyB J (tensorSplit Ψ₁ Ψ₂) := by
    funext x
    obtain ⟨a, b, c⟩ := x
    rw [hψ, applyB, Fintype.sum_prod_type]
    rfl
  rw [hψ']
  exact negativities_applyB_tensor hJ Ψ₁ Ψ₂ h1 h2

/-- **`SplitsC` gives equality**: `N_AB = 0` and `N_AC = N_A`, by exchanging `B` and `C`. -/
theorem negativities_of_splitsC {dA dB dC : ℕ} {ψ : Fin dA × Fin dB × Fin dC → ℂ}
    (h : SplitsC ψ) :
    negativity (reducedAB ψ) = 0 ∧ negativity (reducedAC ψ) = negativity (pureState ψ) := by
  have h' := negativities_of_splitsB ((splitsB_swapBC_iff ψ).2 h)
  rwa [reducedAC_swapBC, reducedAB_swapBC, negativity_pureState_swapBC] at h'

end E32
