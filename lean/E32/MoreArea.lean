module

public import E32.MoreRowSharp

/-!
# OQM E32, further claims: the residual in area-law states

Lyu (arXiv:2611.40361v2, "Conclusion"): if `A` shares `n` Bell pairs with each of `B` and `C`,
then `π_A/N_A² → 1` as `n` grows (`areaLawResidual`).

The `n` Bell pairs between `A` and `B` form a maximally entangled state of Schmidt rank `N = 2ⁿ`
(`bellPairs_eq`), so it suffices to treat `ψ = Φ_{A₁B} ⊗ Φ_{A₂C}` with `Φ(x, y) = κ [x = y]` and
`κ² N = 1` on a finite set `X` of size `N` (`phiPair`):
* `N_A = (N² - 1)/2`: the rows of `ψ` are orthogonal, all of weight `κ²`
  (`negativity_pureState_of_orthogonal`);
* `N_AB = N_AC = (N - 1)/2`: `ρ_AB^{T_A}` is `κ² SWAP ⊗ κ² I` after regrouping the factors, and the
  swap operator has trace norm `N²`.
Hence `π_A/N_A² = 1 - 2/(N + 1)² → 1`.
-/

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E32

section Pairs

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Two maximally entangled pairs, `ψ((a₁, a₂), b, c) = Φ(a₁, b) Φ(a₂, c)` with
`Φ(x, y) = κ [x = y]`. -/
def phiPair (κ : ℝ) : (X × X) × X × X → ℂ := fun v =>
  (if v.1.1 = v.2.1 then (κ : ℂ) else 0) * (if v.1.2 = v.2.2 then (κ : ℂ) else 0)

/-- The swap operator `|x, y⟩ ↦ |y, x⟩` on `X × X`. -/
def swapOp : Matrix (X × X) (X × X) ℂ := Matrix.of fun p q => if p = q.swap then 1 else 0

/-- The identity operator on `X`, written entrywise. -/
def idOp : Matrix X X ℂ := Matrix.of fun x y => if x = y then 1 else 0

/-- Regrouping `((a₁, a₂), b) ↦ ((a₁, b), a₂)`. -/
def regroupAB : (X × X) × X ≃ (X × X) × X where
  toFun v := ((v.1.1, v.2), v.1.2)
  invFun v := ((v.1.1, v.2), v.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype X] in
/-- The swap operator is the identity with its columns permuted. -/
theorem swapOp_eq : (swapOp : Matrix (X × X) (X × X) ℂ) =
    (1 : Matrix (X × X) (X × X) ℂ).submatrix (Equiv.refl (X × X)) (Equiv.prodComm X X) := by
  ext p q
  rw [submatrix_apply, Matrix.one_apply]
  rfl

omit [Fintype X] in
/-- `idOp` is the identity matrix. -/
theorem idOp_eq : (idOp : Matrix X X ℂ) = 1 := by
  ext x y
  rw [Matrix.one_apply]
  rfl

omit [DecidableEq X] in
/-- The identity has trace norm equal to the dimension. -/
theorem traceNorm_one_eq {Y : Type*} [Fintype Y] [DecidableEq Y] :
    traceNorm (1 : Matrix Y Y ℂ) = Fintype.card Y := by
  rw [traceNorm_posSemidef PosSemidef.one, trace_one]
  simp

/-- The swap operator has trace norm `N²`. -/
theorem traceNorm_swapOp : traceNorm (swapOp : Matrix (X × X) (X × X) ℂ) =
    (Fintype.card X : ℝ) ^ 2 := by
  rw [swapOp_eq, traceNorm_submatrix_equiv, traceNorm_one_eq, Fintype.card_prod]
  push_cast
  ring

/-- `ρ_AB^{T_A} = κ² SWAP ⊗ κ² I` after regrouping. -/
theorem partialTranspose_reducedAB_phiPair (κ : ℝ) :
    partialTranspose (reducedAB (phiPair (X := X) κ)) =
      ((((κ ^ 2 : ℝ) : ℂ) • swapOp) ⊗ₖ (((κ ^ 2 : ℝ) : ℂ) • (idOp : Matrix X X ℂ))).submatrix
        regroupAB regroupAB := by
  ext ⟨⟨a₁, a₂⟩, b⟩ ⟨⟨a₁', a₂'⟩, b'⟩
  simp only [partialTranspose, reducedAB, pureState, phiPair, of_apply, submatrix_apply,
    kronecker_apply, regroupAB, Equiv.coe_fn_mk, swapOp, idOp]
  rw [Finset.sum_eq_single a₂' (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  split_ifs <;> simp_all [eq_comm]
  ring

/-- `ρ_AC^{T_A} = κ² I ⊗ κ² SWAP` after regrouping. -/
theorem partialTranspose_reducedAC_phiPair (κ : ℝ) :
    partialTranspose (reducedAC (phiPair (X := X) κ)) =
      ((((κ ^ 2 : ℝ) : ℂ) • (idOp : Matrix X X ℂ)) ⊗ₖ (((κ ^ 2 : ℝ) : ℂ) • swapOp)).submatrix
        (Equiv.prodAssoc X X X) (Equiv.prodAssoc X X X) := by
  ext ⟨⟨a₁, a₂⟩, c⟩ ⟨⟨a₁', a₂'⟩, c'⟩
  simp only [partialTranspose, reducedAC, pureState, phiPair, of_apply, submatrix_apply,
    kronecker_apply, Equiv.prodAssoc_apply, swapOp, idOp]
  rw [Finset.sum_eq_single a₁' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  split_ifs <;> simp_all [eq_comm]
  ring

/-- The trace norm of `κ² SWAP ⊗ κ² I` is `κ⁴ N³`. -/
theorem traceNorm_swap_kron (κ : ℝ) :
    traceNorm ((((κ ^ 2 : ℝ) : ℂ) • (swapOp : Matrix (X × X) (X × X) ℂ)) ⊗ₖ
      (((κ ^ 2 : ℝ) : ℂ) • (idOp : Matrix X X ℂ))) = κ ^ 4 * (Fintype.card X : ℝ) ^ 3 := by
  rw [traceNorm_kronecker, traceNorm_smul, traceNorm_smul, traceNorm_swapOp, idOp_eq,
    traceNorm_one_eq,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg κ)]
  ring

/-- The trace norm of `κ² I ⊗ κ² SWAP` is `κ⁴ N³`. -/
theorem traceNorm_kron_swap (κ : ℝ) :
    traceNorm ((((κ ^ 2 : ℝ) : ℂ) • (idOp : Matrix X X ℂ)) ⊗ₖ
      (((κ ^ 2 : ℝ) : ℂ) • (swapOp : Matrix (X × X) (X × X) ℂ))) =
        κ ^ 4 * (Fintype.card X : ℝ) ^ 3 := by
  rw [traceNorm_kronecker, traceNorm_smul, traceNorm_smul, traceNorm_swapOp, idOp_eq,
    traceNorm_one_eq,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg κ)]
  ring

/-- Every row of `phiPair κ` has weight `κ²`. -/
theorem weight_phiPair {κ : ℝ} (a : X × X) : weight (phiPair (X := X) κ) a = κ ^ 2 := by
  have h : ∑ y : X × X, ‖phiPair (X := X) κ (a, y)‖ ^ 2 = (κ ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [phiPair, norm_mul, mul_pow]
    simp [apply_ite norm, Finset.sum_ite_eq]
    ring
  rw [weight, h, Real.sqrt_sq (sq_nonneg κ)]

/-- The rows of `phiPair κ` are orthogonal. -/
theorem phiPair_orthogonal (κ : ℝ) (k l : X × X) (hkl : k ≠ l) :
    ∑ y, phiPair (X := X) κ (k, y) * star (phiPair (X := X) κ (l, y)) = 0 := by
  obtain ⟨k₁, k₂⟩ := k
  obtain ⟨l₁, l₂⟩ := l
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
  simp only [phiPair]
  by_cases h1 : k₁ = b <;> by_cases h2 : k₂ = c <;> by_cases h3 : l₁ = b <;>
    by_cases h4 : l₂ = c <;> simp [h1, h2, h3, h4]
  exact (hkl (by rw [Prod.mk.injEq]; exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩)).elim

/-- **The negativities of `Φ_{A₁B} ⊗ Φ_{A₂C}`**: for `κ ≥ 0` with `κ² N = 1`, the state is a unit
vector with `N_AB = N_AC = (N - 1)/2` and `N_A = (N² - 1)/2`. -/
theorem negativities_phiPair {κ : ℝ} (hN : κ ^ 2 * Fintype.card X = 1) :
    ∑ v, ‖phiPair (X := X) κ v‖ ^ 2 = 1 ∧
      negativity (reducedAB (phiPair (X := X) κ)) = ((Fintype.card X : ℝ) - 1) / 2 ∧
      negativity (reducedAC (phiPair (X := X) κ)) = ((Fintype.card X : ℝ) - 1) / 2 ∧
      negativity (pureState (phiPair (X := X) κ)) = ((Fintype.card X : ℝ) ^ 2 - 1) / 2 := by
  set N := (Fintype.card X : ℝ)
  have h4 : κ ^ 4 * N ^ 3 = N := by
    have : κ ^ 4 * N ^ 3 = (κ ^ 2 * N) ^ 2 * N := by ring
    rw [this, hN, one_pow, one_mul]
  have hsumw : ∑ a : X × X, weight (phiPair (X := X) κ) a = N := by
    simp only [weight_phiPair, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
    push_cast
    linear_combination N * hN
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sum_weight_sq]
    simp only [weight_phiPair, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      nsmul_eq_mul]
    push_cast
    linear_combination (κ ^ 2 * N + 1) * hN
  · unfold negativity
    rw [partialTranspose_reducedAB_phiPair, traceNorm_submatrix_equiv, traceNorm_swap_kron, h4]
  · unfold negativity
    rw [partialTranspose_reducedAC_phiPair, traceNorm_submatrix_equiv, traceNorm_kron_swap, h4]
  · rw [negativity_pureState_of_orthogonal _ (phiPair_orthogonal κ), hsumw]

end Pairs

/-- A product of `n` Bell pairs is the maximally entangled state of `n` qubit pairs. -/
theorem prod_bell {n : ℕ} (f g : Fin n → Fin 2) :
    ∏ i, bell (f i) (g i) = if f = g then ((((√2)⁻¹ ^ n : ℝ)) : ℂ) else 0 := by
  by_cases h : f = g
  · subst h
    simp [bell, Finset.prod_const]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [bell, hi])

/-- `n` Bell pairs with each of `B` and `C` are `Φ_{A₁B} ⊗ Φ_{A₂C}` with `κ = 2^{-n/2}`. -/
theorem bellPairs_eq (n : ℕ) : bellPairs n = phiPair ((√2)⁻¹ ^ n) := by
  funext v
  simp only [bellPairs, phiPair, prod_bell]

/-- `κ² N = 1` for `κ = (1/√2)ⁿ` and `N = 2ⁿ`. -/
theorem kappa_bell (n : ℕ) :
    ((√2)⁻¹ ^ n) ^ 2 * (Fintype.card (Fin n → Fin 2) : ℝ) = 1 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm n 2, pow_mul,
    inv_sqrt_two_sq, Nat.cast_pow, ← mul_pow]
  norm_num

/-- The residual ratio for `n ≥ 1` Bell pairs: `π_A/N_A² = 1 - 2/(2ⁿ + 1)²`. -/
theorem ratio_bellPairs {n : ℕ} (hn : 1 ≤ n) :
    residualA (bellPairs n) / negativity (pureState (bellPairs n)) ^ 2 =
      1 - 2 / ((2 : ℝ) ^ n + 1) ^ 2 := by
  obtain ⟨-, hAB, hAC, hA⟩ := negativities_phiPair (X := Fin n → Fin 2) (kappa_bell n)
  rw [bellPairs_eq, residualA, hAB, hAC, hA, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_pow]
  push_cast
  have h2 : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h3 : ((2 : ℝ) ^ n) ^ 2 - 1 ≠ 0 := by nlinarith
  have h5 : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- **The residual in area-law states** (Lyu, arXiv:2611.40361v2, "Conclusion"): if `A` shares
`n` Bell pairs with each of `B` and `C`, then `π_A/N_A² → 1`. -/
theorem areaLawResidual : AreaLawResidual := by
  refine ⟨fun n => ?_, ?_⟩
  · rw [bellPairs_eq]
    exact (negativities_phiPair (X := Fin n → Fin 2) (kappa_bell n)).1
  · have h1 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have h2 : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n + 1) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ 1 h1)
    have h3 : Tendsto (fun n : ℕ => 1 - 2 / ((2 : ℝ) ^ n + 1) ^ 2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h2)
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (ratio_bellPairs hn).symm

end E32
