module

public import E32.MoreBasic

/-!
# OQM E32, further claims: mixed states

Lyu (arXiv:2611.40361v2, "Conclusion", Eq. (4)): "Let `ρ = ∑_k p_k |ψ_k⟩⟨ψ_k|` be any
decomposition of a state `ρ` of `ABC` into pure states. Since the negativity is convex, the
triangle inequality in `ℝ²` and Theorem 1 give `(N_AB² + N_AC²)^{1/2} ≤ ∑_k p_k N_A(ψ_k)`, and the
smallest right side is the convex-roof extended negativity." (`mixedMonogamy`)

* `negativity_sum_le`: convexity of the negativity (triangle inequality for the trace norm).
* `linear_le_of_sq`: for a unit vector `(u, v)`, `x² + y² ≤ z²` gives `u x + v y ≤ z`. Choosing
  `(u, v)` along `(N_AB(ρ), N_AC(ρ))` replaces the triangle inequality in `ℝ²`.
* The set of decompositions is nonempty (spectral decomposition), so the infimum `crenABC` is at
  least `(N_AB² + N_AC²)^{1/2}`.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace E32

section Convex

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- The partial transpose commutes with real convex combinations. -/
theorem partialTranspose_sum_smul {n : ℕ} (p : Fin n → ℝ)
    (M : Fin n → Matrix (X × Y) (X × Y) ℂ) :
    partialTranspose (∑ k, (p k : ℂ) • M k) = ∑ k, (p k : ℂ) • partialTranspose (M k) := by
  ext a b
  simp [partialTranspose, Matrix.sum_apply]

/-- **Convexity of the negativity**: `N(∑ p_k M_k) ≤ ∑ p_k N(M_k)` for probabilities `p_k`. -/
theorem negativity_sum_le {n : ℕ} (p : Fin n → ℝ) (hp : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (M : Fin n → Matrix (X × Y) (X × Y) ℂ) :
    negativity (∑ k, (p k : ℂ) • M k) ≤ ∑ k, p k * negativity (M k) := by
  unfold negativity
  rw [partialTranspose_sum_smul]
  have h1 := traceNorm_sum_le Finset.univ fun k => (p k : ℂ) • partialTranspose (M k)
  have h3 : ∀ k, traceNorm ((p k : ℂ) • partialTranspose (M k)) =
      p k * traceNorm (partialTranspose (M k)) := fun k => by
    rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hp k)]
  simp only [h3] at h1
  have h2 : ∑ k, p k * ((traceNorm (partialTranspose (M k)) - 1) / 2) =
      (∑ k, p k * traceNorm (partialTranspose (M k)) - ∑ k, p k) / 2 := by
    rw [eq_div_iff two_ne_zero, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h2, hp1]
  linarith

end Convex

section Reduced

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

omit [Fintype A] [Fintype B] in
/-- Tracing out `C` from a convex combination of pure states. -/
theorem traceOutC_sum_smul {n : ℕ} (p : Fin n → ℝ) (ψ : Fin n → A × B × C → ℂ) :
    traceOutC (∑ k, (p k : ℂ) • pureState (ψ k)) = ∑ k, (p k : ℂ) • reducedAB (ψ k) := by
  ext a b
  simp only [traceOutC, reducedAB, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype A] [Fintype C] in
/-- Tracing out `B` from a convex combination of pure states. -/
theorem traceOutB_sum_smul {n : ℕ} (p : Fin n → ℝ) (ψ : Fin n → A × B × C → ℂ) :
    traceOutB (∑ k, (p k : ℂ) • pureState (ψ k)) = ∑ k, (p k : ℂ) • reducedAC (ψ k) := by
  ext a b
  simp only [traceOutB, reducedAC, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_comm

/-- Tracing out `C` keeps the trace. -/
theorem trace_traceOutC (ρ : Matrix (A × B × C) (A × B × C) ℂ) :
    (traceOutC ρ).trace = ρ.trace := by
  simp only [Matrix.trace, diag_apply, traceOutC, of_apply, Fintype.sum_prod_type]

/-- Tracing out `B` keeps the trace. -/
theorem trace_traceOutB (ρ : Matrix (A × B × C) (A × B × C) ℂ) :
    (traceOutB ρ).trace = ρ.trace := by
  simp only [Matrix.trace, diag_apply, traceOutB, of_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

end Reduced

/-- For a unit vector `(u, v)`, `x² + y² ≤ z²` and `z ≥ 0` give `u x + v y ≤ z`. -/
theorem linear_le_of_sq {u v x y z : ℝ} (huv : u ^ 2 + v ^ 2 = 1) (hz : 0 ≤ z)
    (h : x ^ 2 + y ^ 2 ≤ z ^ 2) : u * x + v * y ≤ z := by
  have e : (u * x + v * y) ^ 2 + (u * y - v * x) ^ 2 = (u ^ 2 + v ^ 2) * (x ^ 2 + y ^ 2) := by
    ring
  rw [huv, one_mul] at e
  have h1 : (u * x + v * y) ^ 2 ≤ z ^ 2 := by nlinarith [sq_nonneg (u * y - v * x)]
  exact (abs_le_of_sq_le_sq' h1 hz).2

/-- Every state has a decomposition into pure states (its spectral decomposition). -/
theorem exists_pureDecomposition {dA dB dC : ℕ}
    {ρ : Matrix (Fin dA × Fin dB × Fin dC) (Fin dA × Fin dB × Fin dC) ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) :
    ∃ (n : ℕ) (p : Fin n → ℝ) (ψ : Fin n → Fin dA × Fin dB × Fin dC → ℂ),
      IsPureDecomposition ρ p ψ := by
  have hH := hρ.isHermitian
  set W : Matrix (Fin dA × Fin dB × Fin dC) (Fin dA × Fin dB × Fin dC) ℂ :=
    (hH.eigenvectorUnitary : Matrix (Fin dA × Fin dB × Fin dC) (Fin dA × Fin dB × Fin dC) ℂ)
    with hWdef
  set e := (Fintype.equivFin (Fin dA × Fin dB × Fin dC)).symm
  have hWW : Wᴴ * W = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
  refine ⟨_, fun k => hH.eigenvalues (e k), fun k x => W x (e k),
    fun k => hρ.eigenvalues_nonneg _, ?_, fun k => ?_, ?_⟩
  · rw [e.sum_comp (fun i => hH.eigenvalues i), ← re_trace_eq_sum_eigenvalues hH, htr,
      Complex.one_re]
  · have h := congrFun (congrFun hWW (e k)) (e k)
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simp only [conjTranspose_apply] at h
    have h2 : ∑ x, star (W x (e k)) * W x (e k) = ((∑ x, ‖W x (e k)‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    rw [h2] at h
    exact_mod_cast h
  · ext a b
    have h := congrFun (congrFun (hermitian_eq_mul hH) a) b
    rw [h, Matrix.mul_apply, Matrix.sum_apply]
    simp only [Matrix.mul_diagonal, conjTranspose_apply, Matrix.smul_apply, pureState, of_apply,
      smul_eq_mul]
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun k _ => by rw [← hWdef]; ring

/-- **OQM E32, mixed states** (Lyu, arXiv:2611.40361v2, Eq. (4)): for every state `ρ` of three
parties of finite dimensions, `N_AB² + N_AC² ≤ N^cr_{A|BC}(ρ)²`. -/
theorem mixedMonogamy : MixedMonogamy := by
  intro dA dB dC ρ hρ htr
  have hx : 0 ≤ negativity (traceOutC ρ) := negativity_nonneg (by rw [trace_traceOutC, htr])
  have hy : 0 ≤ negativity (traceOutB ρ) := negativity_nonneg (by rw [trace_traceOutB, htr])
  set x := negativity (traceOutC ρ)
  set y := negativity (traceOutB ρ)
  set L := √(x ^ 2 + y ^ 2) with hLdef
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hL2 : L ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hbound : ∀ r ∈ {r : ℝ | ∃ (n : ℕ) (p : Fin n → ℝ)
      (ψ : Fin n → Fin dA × Fin dB × Fin dC → ℂ),
      IsPureDecomposition ρ p ψ ∧ r = ∑ k, p k * negativity (pureState (ψ k))}, L ≤ r := by
    rintro r ⟨n, p, ψ, ⟨hp, hp1, hψ, hρeq⟩, rfl⟩
    have hxk : x ≤ ∑ k, p k * negativity (reducedAB (ψ k)) := by
      simp only [x]
      rw [hρeq, traceOutC_sum_smul]
      exact negativity_sum_le p hp hp1 _
    have hyk : y ≤ ∑ k, p k * negativity (reducedAC (ψ k)) := by
      simp only [y]
      rw [hρeq, traceOutB_sum_smul]
      exact negativity_sum_le p hp hp1 _
    have hz : ∀ k, 0 ≤ negativity (pureState (ψ k)) := fun k =>
      (negativity_nonneg_three (hψ k)).1
    by_cases hL : L = 0
    · rw [hL]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (hz k)
    have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hL)
    have huv : (x / L) ^ 2 + (y / L) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← hL2, div_self (by positivity)]
    have hk : ∀ k, x / L * negativity (reducedAB (ψ k)) + y / L * negativity (reducedAC (ψ k))
        ≤ negativity (pureState (ψ k)) := fun k =>
      linear_le_of_sq huv (hz k) (negativityMonogamy _ _ _ (ψ k) (hψ k))
    have e1 : L = x / L * x + y / L * y := by
      field_simp
      linarith
    calc L = x / L * x + y / L * y := e1
      _ ≤ x / L * ∑ k, p k * negativity (reducedAB (ψ k)) +
          y / L * ∑ k, p k * negativity (reducedAC (ψ k)) :=
        add_le_add (mul_le_mul_of_nonneg_left hxk (by positivity))
          (mul_le_mul_of_nonneg_left hyk (by positivity))
      _ = ∑ k, p k * (x / L * negativity (reducedAB (ψ k)) +
          y / L * negativity (reducedAC (ψ k))) := by
        simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k, p k * negativity (pureState (ψ k)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hk k) (hp k)
  obtain ⟨n, p, ψ, hdec⟩ := exists_pureDecomposition hρ htr
  have hLS : L ≤ crenABC ρ := le_csInf ⟨_, n, p, ψ, hdec, rfl⟩ hbound
  rw [← hL2]
  exact pow_le_pow_left₀ hL0 hLS 2

end E32
