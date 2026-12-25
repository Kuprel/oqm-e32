module

public import E32.MoreExponent

/-!
# OQM E32, further claims: Lemma 1 (row dominance) is sharp

Lyu (arXiv:2611.40361v2, after Lemma 1): for `ψ = (|000⟩ + x|101⟩ + y|110⟩)/√2` with
`x² + y² = 1`, the singlet projectors `P = Q` on `AB` and `AC` and `(p, q) = (y, x)`, the matrix
`M` of Lemma 1 has `M_00 = 0` and `M_01 = 0`, so the row bound `M_00 + ∑_{j ∈ S} M_0j ≥ 0` is an
equality for `S = {1}` (`rowDominanceSharp`). Every quantity is a finite sum over qubits; the
blocks of `P` in the Schmidt basis `|0⟩, |1⟩` of `A` are its submatrices (`schmidtBlock_uRow`).
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E32

/-- `(1/√2)(1/√2) = 1/2` in `ℂ`. -/
theorem inv_sqrt_two_mul_self : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- `(1/√2)² = 1/2`. -/
theorem inv_sqrt_two_sq : ((√2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- `|v⟩⟨v|` is idempotent for a unit vector `v`. -/
theorem vecMulVec_idem {n : Type*} [Fintype n] {v : n → ℂ} (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    vecMulVec v (star v) * vecMulVec v (star v) = vecMulVec v (star v) := by
  have hsum : ∑ k, star (v k) * v k = 1 := by
    have : ∑ k, star (v k) * v k = ((∑ k, ‖v k‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    rw [this, hv, Complex.ofReal_one]
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
  calc ∑ k, v i * star (v k) * (v k * star (v j))
      = v i * star (v j) * ∑ k, star (v k) * v k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = v i * star (v j) := by rw [hsum, mul_one]

/-- The singlet is a unit vector. -/
theorem sum_norm_sq_singlet : ∑ v, ‖singlet v‖ ^ 2 = 1 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, singlet]
  simp only [Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero, and_true, and_false,
    ite_true, ite_false, norm_zero, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    inv_sqrt_two_sq]
  norm_num

/-- In the Schmidt basis `|0⟩, |1⟩`, the blocks of an operator are its submatrices. -/
theorem schmidtBlock_uRow {X : Type*} (P : Matrix (Fin 2 × X) (Fin 2 × X) ℂ) (i j : Fin 2) :
    schmidtBlock uRow P i j = P.submatrix (Prod.mk i) (Prod.mk j) := by
  ext x x'
  fin_cases i <;> fin_cases j <;> simp [schmidtBlock, uRow]

/-- `⟨w_1|Z_01|w_0⟩ = -(x² + y²)/2`. -/
theorem inner_blockZ_wRow (x y : ℝ) :
    star (wRow x y 1) ⬝ᵥ (blockZ y x uRow singletProj singletProj 0 1 *ᵥ wRow x y 0) =
      -((x * x + y * y : ℝ) : ℂ) / 2 := by
  simp only [blockZ, schmidtBlock_uRow]
  simp [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, wRow, singletProj,
    vecMulVec, singlet]
  rw [inv_sqrt_two_mul_self]
  ring

/-- `M_00 = 0`: both projectors vanish on `|0⟩_A|w_0⟩`. -/
theorem rowMatrix_zero_zero (x y : ℝ) :
    rowMatrix y x uRow (wRow x y) singletProj singletProj 0 0 = 0 := by
  simp only [rowMatrix, ite_true, blockZ, schmidtBlock_uRow]
  simp [dotProduct, mulVec, wRow, singletProj, vecMulVec, singlet]

/-- The state `psiRow x y` in Schmidt form. -/
theorem isSchmidtForm_psiRow {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    IsSchmidtForm (psiRow x y) sRow uRow (wRow x y) := by
  refine ⟨fun i => by simp only [sRow]; positivity, fun i j => ?_, fun i j => ?_,
    fun a b c => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [uRow]
  · fin_cases i <;> fin_cases j <;> simp [wRow, Fintype.sum_prod_type]
    have : ((x * x + y * y : ℝ) : ℂ) = 1 := by
      rw [← sq, ← sq, hxy, Complex.ofReal_one]
    push_cast at this
    exact this
  · fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [psiRow, sRow, uRow, wRow] <;> ring

/-- **Lemma 1 is sharp** (Lyu, arXiv:2611.40361v2, after Lemma 1). -/
theorem rowDominanceSharp : RowDominanceSharp := by
  intro x y hx hy hxy
  have hZ : star (wRow x y 1) ⬝ᵥ (blockZ y x uRow singletProj singletProj 0 1 *ᵥ wRow x y 0) =
      -1 / 2 := by
    rw [inner_blockZ_wRow, ← sq, ← sq, hxy, Complex.ofReal_one]
  have h01 : rowMatrix y x uRow (wRow x y) singletProj singletProj 0 1 = 0 := by
    simp only [rowMatrix, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ite_false]
    rw [hZ]
    norm_num
  refine ⟨?_, isSchmidtForm_psiRow hxy, posSemidef_vecMulVec_self_star singlet,
    posSemidef_one_sub_vecMulVec sum_norm_sq_singlet, vecMulVec_idem sum_norm_sq_singlet, ?_,
    hy, hx, by linarith, hZ, rowMatrix_zero_zero x y, h01, ?_⟩
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, psiRow]
    simp only [Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero, and_true, and_false,
      and_self, ite_true, ite_false, norm_zero, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, div_pow, inv_sqrt_two_sq, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by
        norm_num)]
    linear_combination hxy / 2
  · ext v
    simp [mulVec, dotProduct, singletProj, vecMulVec, singlet]
  · rw [Finset.sum_singleton, rowMatrix_zero_zero, h01, add_zero]

end E32
