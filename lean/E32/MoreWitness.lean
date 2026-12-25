module

public import E32.MoreBasic

/-!
# OQM E32, further claims: the witness form of the monogamy inequality

Lyu (arXiv:2611.40361v2, "Witness form", Eq. (2)): for a pure state `ψ`, Eq. (1) holds if and only
if `N_A + Tr Wψ^{T_A} ≥ 0` for every `W = p P ⊗ I_C + q Q ⊗ I_B` with `0 ≤ P, Q ≤ I`, `p, q ≥ 0`
and `p² + q² ≤ 1` (`witnessForm`).

* `Tr Wψ^{T_A} = p Tr P ρ_AB^{T_A} + q Tr Q ρ_AC^{T_A}` (`trace_witnessOp`).
* "If": the optimal witnesses (`exists_effect`) give `-Tr P ρ_AB^{T_A} = N_AB`, and the unit vector
  `(p, q)` along `(N_AB, N_AC)`.
* "Only if": `-Tr P ρ^{T_A} ≤ N(ρ)` for every effect (`neg_le_effect`), and
  `p x + q y ≤ (x² + y²)^{1/2}` for `p² + q² ≤ 1`.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace E32

section Trace

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [DecidableEq A] [DecidableEq B] in
/-- `Tr (P ⊗ I_C) ψ^{T_A} = Tr P ρ_AB^{T_A}`. -/
theorem trace_kron_one_partialTranspose (P : Matrix (A × B) (A × B) ℂ) (ψ : A × B × C → ℂ) :
    ((Matrix.of fun x y => P (x.1, x.2.1) (y.1, y.2.1) * (if x.2.2 = y.2.2 then (1 : ℂ) else 0) :
      Matrix (A × B × C) (A × B × C) ℂ) * partialTranspose (pureState ψ)).trace =
    (P * partialTranspose (reducedAB ψ)).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, of_apply, partialTranspose, reducedAB,
    pureState, Fintype.sum_prod_type]
  simp only [mul_ite, ite_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a' _ => Finset.sum_comm

omit [DecidableEq A] [DecidableEq C] in
/-- `Tr (Q ⊗ I_B) ψ^{T_A} = Tr Q ρ_AC^{T_A}`. -/
theorem trace_one_kron_partialTranspose (Q : Matrix (A × C) (A × C) ℂ) (ψ : A × B × C → ℂ) :
    ((Matrix.of fun x y => Q (x.1, x.2.2) (y.1, y.2.2) * (if x.2.1 = y.2.1 then (1 : ℂ) else 0) :
      Matrix (A × B × C) (A × B × C) ℂ) * partialTranspose (pureState ψ)).trace =
    (Q * partialTranspose (reducedAC ψ)).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, of_apply, partialTranspose, reducedAC,
    pureState, Fintype.sum_prod_type]
  simp only [mul_ite, ite_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.mul_sum, Finset.sum_ite_irrel, Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a' _ => Finset.sum_comm

omit [DecidableEq A] in
/-- `Tr Wψ^{T_A} = p Tr P ρ_AB^{T_A} + q Tr Q ρ_AC^{T_A}`. -/
theorem trace_witnessOp (p q : ℝ) (P : Matrix (A × B) (A × B) ℂ) (Q : Matrix (A × C) (A × C) ℂ)
    (ψ : A × B × C → ℂ) :
    (witnessOp p q P Q * partialTranspose (pureState ψ)).trace =
      (p : ℂ) * (P * partialTranspose (reducedAB ψ)).trace +
        (q : ℂ) * (Q * partialTranspose (reducedAC ψ)).trace := by
  have h : witnessOp p q P Q =
      (p : ℂ) • (Matrix.of fun x y => P (x.1, x.2.1) (y.1, y.2.1) *
        (if x.2.2 = y.2.2 then (1 : ℂ) else 0) : Matrix (A × B × C) (A × B × C) ℂ) +
      (q : ℂ) • (Matrix.of fun x y => Q (x.1, x.2.2) (y.1, y.2.2) *
        (if x.2.1 = y.2.1 then (1 : ℂ) else 0) : Matrix (A × B × C) (A × B × C) ℂ) := by
    ext x y
    rw [witnessOp, of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, of_apply,
      of_apply, smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc]
  rw [h, Matrix.add_mul, trace_add, Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul,
    trace_kron_one_partialTranspose, trace_one_kron_partialTranspose, smul_eq_mul, smul_eq_mul]

end Trace

/-- **The witness form, Eq. (2)** (Lyu, arXiv:2611.40361v2, "Witness form"): for a pure state,
`N_AB² + N_AC² ≤ N_A²` holds if and only if `N_A + Tr Wψ^{T_A} ≥ 0` for every witness `W`. -/
theorem witnessForm : WitnessForm := by
  intro dA dB dC ψ hψ
  obtain ⟨hz, hx, hy⟩ := negativity_nonneg_three hψ
  have hpure := trace_pureState_eq_one hψ
  have htrAB : (partialTranspose (reducedAB ψ)).trace.re = 1 := by
    rw [trace_partialTranspose, trace_reducedAB, hpure, Complex.one_re]
  have htrAC : (partialTranspose (reducedAC ψ)).trace.re = 1 := by
    rw [trace_partialTranspose, trace_reducedAC, hpure, Complex.one_re]
  have hre : ∀ (p q : ℝ) (P : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (Q : Matrix (Fin dA × Fin dC) (Fin dA × Fin dC) ℂ),
      (witnessOp p q P Q * partialTranspose (pureState ψ)).trace.re =
        p * (P * partialTranspose (reducedAB ψ)).trace.re +
          q * (Q * partialTranspose (reducedAC ψ)).trace.re := by
    intro p q P Q
    rw [trace_witnessOp, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  set x := negativity (reducedAB ψ)
  set y := negativity (reducedAC ψ)
  set z := negativity (pureState ψ)
  constructor
  · intro h P Q hP hP1 hQ hQ1 p q hp hq hpq
    have h1 := neg_le_effect (isHermitian_partialTranspose (isHermitian_reducedAB ψ)) hP hP1
    have h2 := neg_le_effect (isHermitian_partialTranspose (isHermitian_reducedAC ψ)) hQ hQ1
    rw [htrAB] at h1
    rw [htrAC] at h2
    have e1 : -x ≤ (P * partialTranspose (reducedAB ψ)).trace.re := by
      simp only [x, negativity]
      linarith
    have e2 : -y ≤ (Q * partialTranspose (reducedAC ψ)).trace.re := by
      simp only [y, negativity]
      linarith
    have key : p * x + q * y ≤ z := by
      have e : (p * x + q * y) ^ 2 + (p * y - q * x) ^ 2 = (p ^ 2 + q ^ 2) * (x ^ 2 + y ^ 2) := by
        ring
      have h4 := mul_le_mul_of_nonneg_right hpq (add_nonneg (sq_nonneg x) (sq_nonneg y))
      have h3 : (p * x + q * y) ^ 2 ≤ z ^ 2 := by nlinarith [sq_nonneg (p * y - q * x)]
      exact (abs_le_of_sq_le_sq' h3 hz).2
    rw [hre]
    nlinarith [mul_le_mul_of_nonneg_left e1 hp, mul_le_mul_of_nonneg_left e2 hq]
  · intro h
    obtain ⟨P, hP, hP1, hPtr⟩ :=
      exists_effect (isHermitian_partialTranspose (isHermitian_reducedAB ψ))
    obtain ⟨Q, hQ, hQ1, hQtr⟩ :=
      exists_effect (isHermitian_partialTranspose (isHermitian_reducedAC ψ))
    rw [htrAB] at hPtr
    rw [htrAC] at hQtr
    have hPx : (P * partialTranspose (reducedAB ψ)).trace.re = -x := by
      rw [hPtr]
      rfl
    have hQy : (Q * partialTranspose (reducedAC ψ)).trace.re = -y := by
      rw [hQtr]
      rfl
    by_cases h0 : x ^ 2 + y ^ 2 = 0
    · rw [h0]
      exact sq_nonneg z
    · have hL : 0 < √(x ^ 2 + y ^ 2) :=
        Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm h0))
      set L := √(x ^ 2 + y ^ 2)
      have hL2 : L ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
      have huv : (x / L) ^ 2 + (y / L) ^ 2 ≤ 1 := by
        rw [div_pow, div_pow, ← add_div, ← hL2, div_self (by positivity)]
      have h1 := h P Q hP hP1 hQ hQ1 (x / L) (y / L) (div_nonneg hx hL.le)
        (div_nonneg hy hL.le) huv
      rw [hre, hPx, hQy] at h1
      have e1 : x / L * x + y / L * y = L := by
        field_simp
        linarith
      have hLz : L ≤ z := by nlinarith
      rw [← hL2]
      exact pow_le_pow_left₀ hL.le hLz 2

end E32
