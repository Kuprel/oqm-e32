module

public import E32.MoreTight
public import E32.MoreUnitary
public import E32.TraceNorm

/-!
# OQM E32, further claims: from the tight relations to the split form

Let `ψ(a, b, c) = ∑_i V_{a,i} F_i(b, c)` for a unitary `V` on `A` and rows `F_i` (matrices on
`B × C`) of norms `s_i` with `∑ s_i² = 1`, and suppose `F_jᴴ F_i = 0` for `i ≠ j` and
`s_j² F_iᴴ F_i = s_i² F_jᴴ F_j` (the conclusions of `tight_q0`). Then `F_iᴴ F_i = s_i² Σ` with
`Σ = ∑_k F_kᴴ F_k`; diagonalize `Σ = W diag(μ) Wᴴ`. The columns `g_{ik}` of `F_i W` are orthogonal
with norms `s_i √μ_k`, so the normalized columns with `s_i μ_k ≠ 0` form an orthonormal family in
`C^{d_B}`, which extends to a unitary `U` (`exists_unitary_extend`), and
`ψ(a, b, c) = ∑_{i,k} g_{ik}(b) V_{a,i} conj W_{c,k}` is `ψ = Ψ_{AB₁} ⊗ Ψ_{B₂C}` with
`Ψ₁(a, i) = s_i V_{a,i}` and `Ψ₂(k, c) = √μ_k conj W_{c,k}` (`splitsB_of_rows`). This is the
purification argument: `ρ_AC` is a product, so `ψ` is a product of purifications up to an isometry
on `B`.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace E32

/-- A sum over `ι` of terms that vanish outside `{i | p i}` is a sum over `Fin (card {i | p i})`. -/
theorem sum_eq_sum_fin_subtype {ι M : Type*} [Fintype ι] [AddCommMonoid M] (p : ι → Prop)
    [DecidablePred p] (f : ι → M) (hf : ∀ i, ¬ p i → f i = 0) :
    ∑ i, f i = ∑ i' : Fin (Fintype.card {i // p i}), f ((Fintype.equivFin {i // p i}).symm i') := by
  rw [← Fintype.sum_subtype_add_sum_subtype p f]
  have h2 : ∑ i : {i // ¬ p i}, f i = 0 := Finset.sum_eq_zero fun i _ => hf i i.2
  rw [h2, add_zero]
  exact ((Fintype.equivFin {i // p i}).symm.sum_comp (fun i => f i)).symm

/-- **The split form from the tight relations** (the purification step). -/
theorem splitsB_of_rows {dA dB dC : ℕ} {V : Matrix (Fin dA) (Fin dA) ℂ}
    (hV : V ∈ unitaryGroup (Fin dA) ℂ) (F : Fin dA → Matrix (Fin dB) (Fin dC) ℂ)
    (s : Fin dA → ℝ) (hF : ∀ i, ip (F i) (F i) = s i ^ 2)
    (hsum : ∑ i, s i ^ 2 = 1) (h0 : ∀ i j, i ≠ j → (F j)ᴴ * F i = 0)
    (h1 : ∀ i j, (s j ^ 2) • ((F i)ᴴ * F i) = (s i ^ 2) • ((F j)ᴴ * F j))
    (ψ : Fin dA × Fin dB × Fin dC → ℂ) (hψ : ∀ a b c, ψ (a, b, c) = ∑ i, V a i * F i b c) :
    SplitsB ψ := by
  classical
  -- `F_iᴴ F_i = s_i² Σ`
  set S : Matrix (Fin dC) (Fin dC) ℂ := ∑ k, (F k)ᴴ * F k with hSdef
  have hFF : ∀ i, (F i)ᴴ * F i = (s i ^ 2) • S := by
    intro i
    have e : ∑ j, (s j ^ 2) • ((F i)ᴴ * F i) = ∑ j, (s i ^ 2) • ((F j)ᴴ * F j) :=
      Finset.sum_congr rfl fun j _ => h1 i j
    rwa [← Finset.sum_smul, hsum, one_smul, ← Finset.smul_sum] at e
  have hSpsd : S.PosSemidef :=
    posSemidef_sum _ fun k _ => posSemidef_conjTranspose_mul_self (F k)
  have hS := hSpsd.isHermitian
  set W : Matrix (Fin dC) (Fin dC) ℂ := (hS.eigenvectorUnitary : Matrix (Fin dC) (Fin dC) ℂ)
    with hWdef
  set μ : Fin dC → ℝ := hS.eigenvalues with hμdef
  have hμ : ∀ k, 0 ≤ μ k := hSpsd.eigenvalues_nonneg
  have hWu : W ∈ unitaryGroup (Fin dC) ℂ := hS.eigenvectorUnitary.2
  have hWW : Wᴴ * W = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.1 hWu
  have hWW' : W * Wᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff.1 hWu
  have hdec : S = W * diagonal (fun k => (μ k : ℂ)) * Wᴴ := hermitian_eq_mul hS
  have hWSW : Wᴴ * S * W = diagonal (fun k => (μ k : ℂ)) := by
    rw [hdec]
    simp only [← Matrix.mul_assoc, hWW, Matrix.one_mul]
    rw [Matrix.mul_assoc, hWW, Matrix.mul_one]
  -- the columns of `G_i = F_i W`
  set G : Fin dA → Matrix (Fin dB) (Fin dC) ℂ := fun i => F i * W with hGdef
  have hGG : ∀ i j k l, ∑ b, star (G j b l) * G i b k =
      if i = j ∧ l = k then ((s i ^ 2 * μ k : ℝ) : ℂ) else 0 := by
    intro i j k l
    have e : (G j)ᴴ * G i = Wᴴ * ((F j)ᴴ * F i) * W := by
      simp only [hGdef, conjTranspose_mul, Matrix.mul_assoc]
    have e2 := congrFun (congrFun e l) k
    rw [Matrix.mul_apply] at e2
    simp only [conjTranspose_apply] at e2
    rw [e2]
    by_cases hij : i = j
    · subst hij
      rw [hFF, Matrix.mul_smul, Matrix.smul_mul, hWSW]
      by_cases hlk : l = k
      · subst hlk
        simp
      · simp [hlk]
    · rw [h0 i j hij]
      simp [hij]
  have hFG : ∀ i b c, F i b c = ∑ k, G i b k * star (W c k) := by
    intro i b c
    have e : F i = G i * Wᴴ := by rw [hGdef, Matrix.mul_assoc, hWW', Matrix.mul_one]
    rw [e, Matrix.mul_apply]
    simp only [conjTranspose_apply]
  have hFzero : ∀ i, s i = 0 → F i = 0 := fun i h =>
    eq_zero_of_ip_self (by rw [hF, h]; ring)
  have hGzero : ∀ i k b, μ k = 0 → G i b k = 0 := by
    intro i k b hk
    have e := hGG i i k k
    rw [ite_eq_left ⟨rfl, rfl⟩, hk, mul_zero, Complex.ofReal_zero] at e
    have e' : ∑ b, ‖G i b k‖ ^ 2 = 0 := by
      have : ∑ b, star (G i b k) * G i b k = ((∑ b, ‖G i b k‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Complex.star_def, Complex.conj_mul']
      rw [this] at e
      exact_mod_cast e
    have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖G i b k‖).1 e' b
      (Finset.mem_univ b)
    simpa using this
  -- the supports and the normalized columns
  set m := Fintype.card {i // s i ≠ 0}
  set n := Fintype.card {k // μ k ≠ 0}
  set eA : Fin m ≃ {i // s i ≠ 0} := (Fintype.equivFin {i // s i ≠ 0}).symm
  set eC : Fin n ≃ {k // μ k ≠ 0} := (Fintype.equivFin {k // μ k ≠ 0}).symm
  set g : Fin m × Fin n → Fin dB → ℂ := fun x b =>
    G (eA x.1) b (eC x.2) * (((s (eA x.1) * √(μ (eC x.2)))⁻¹ : ℝ) : ℂ) with hgdef
  have hpos : ∀ x : Fin m × Fin n, s (eA x.1) * √(μ (eC x.2)) ≠ 0 := fun x =>
    mul_ne_zero (eA x.1).2 (Real.sqrt_ne_zero'.2
      (lt_of_le_of_ne (hμ _) (Ne.symm (eC x.2).2)))
  have hg : ∀ x y, ∑ b, star (g x b) * g y b = if x = y then 1 else 0 := by
    intro x y
    have e : ∑ b, star (g x b) * g y b =
        (((s (eA x.1) * √(μ (eC x.2)))⁻¹ * (s (eA y.1) * √(μ (eC y.2)))⁻¹ : ℝ) : ℂ) *
          ∑ b, star (G (eA x.1) b (eC x.2)) * G (eA y.1) b (eC y.2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [hgdef, star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
    rw [e, hGG]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, ← Complex.ofReal_mul, ← Complex.ofReal_one]
      congr 1
      have h3 := hpos x
      have h4 : √(μ (eC x.2)) ^ 2 = μ (eC x.2) := Real.sq_sqrt (hμ _)
      field_simp
      rw [h4]
      exact div_self (mul_ne_zero (eA x.1).2 (eC x.2).2)
    · have hne : ¬ ((eA y.1 : Fin dA) = eA x.1 ∧ (eC x.2 : Fin dC) = eC y.2) := by
        rintro ⟨h1, h2⟩
        apply hxy
        have e1 : y.1 = x.1 := eA.injective (Subtype.ext h1)
        have e2 : x.2 = y.2 := eC.injective (Subtype.ext h2)
        exact Prod.ext e1.symm e2
      rw [ite_eq_right hne, ite_eq_right hxy, mul_zero]
  obtain ⟨e, he, U, hU, hUg⟩ := exists_unitary_extend g hg
  -- the two factors
  set Ψ₁ : Fin dA × Fin m → ℂ := fun y => V y.1 (eA y.2) * (s (eA y.2) : ℂ) with hΨ₁def
  set Ψ₂ : Fin n × Fin dC → ℂ := fun y => (√(μ (eC y.1)) : ℂ) * star (W y.2 (eC y.1))
    with hΨ₂def
  have hcol : ∀ i, ∑ a, ‖V a i‖ ^ 2 = 1 := by
    intro i
    have hVV : Vᴴ * V = 1 := by
      rw [← star_eq_conjTranspose]
      exact mem_unitaryGroup_iff'.1 hV
    have e := congrFun (congrFun hVV i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
    have : ∑ a, star (V a i) * V a i = ((∑ a, ‖V a i‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    simp only [conjTranspose_apply] at e
    rw [this] at e
    exact_mod_cast e
  have hcolW : ∀ k, ∑ c, ‖W c k‖ ^ 2 = 1 := by
    intro k
    have e := congrFun (congrFun hWW k) k
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
    have : ∑ c, star (W c k) * W c k = ((∑ c, ‖W c k‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    simp only [conjTranspose_apply] at e
    rw [this] at e
    exact_mod_cast e
  have hsumμ : ∑ k, μ k = 1 := by
    rw [hμdef, ← re_trace_eq_sum_eigenvalues hS, hSdef, trace_sum, Complex.re_sum]
    rw [← hsum]
    exact Finset.sum_congr rfl fun k _ => hF k
  refine ⟨m, n, e, he, U, hU, Ψ₁, Ψ₂, ?_, ?_, ?_⟩
  · -- `‖Ψ₁‖ = 1`
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have e1 : ∀ i' : Fin m, ∑ a, ‖Ψ₁ (a, i')‖ ^ 2 = s (eA i') ^ 2 := by
      intro i'
      simp only [hΨ₁def, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        ← Finset.sum_mul, hcol, one_mul]
    simp only [e1]
    rw [← hsum, sum_eq_sum_fin_subtype (fun i => s i ≠ 0) (fun i => s i ^ 2)
      (fun i h => by rw [not_not.1 h]; ring)]
  · -- `‖Ψ₂‖ = 1`
    rw [Fintype.sum_prod_type]
    have e1 : ∀ k' : Fin n, ∑ c, ‖Ψ₂ (k', c)‖ ^ 2 = μ (eC k') := by
      intro k'
      simp only [hΨ₂def, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, mul_pow,
        sq_abs, ← Finset.mul_sum, hcolW, mul_one]
      exact Real.sq_sqrt (hμ _)
    simp only [e1]
    rw [← hsumμ, sum_eq_sum_fin_subtype (fun k => μ k ≠ 0) (fun k => μ k)
      (fun k h => not_not.1 h)]
  · -- the factorization
    intro a b c
    rw [hψ]
    have e1 : ∑ i, V a i * F i b c = ∑ i, ∑ k, V a i * (G i b k * star (W c k)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hFG, Finset.mul_sum]
    rw [e1, sum_eq_sum_fin_subtype (fun i => s i ≠ 0) _ (fun i h => by
      rw [show G i = 0 by rw [hGdef]; simp only; rw [hFzero i (not_not.1 h), Matrix.zero_mul]]
      simp)]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [sum_eq_sum_fin_subtype (fun k => μ k ≠ 0) _ (fun k h => by
      rw [hGzero _ k b (not_not.1 h)]
      simp)]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [hUg b (i', k')]
    have h3 := hpos (i', k')
    simp only [hgdef, hΨ₁def, hΨ₂def]
    have h4 : (((s (eA i') * √(μ (eC k')))⁻¹ : ℝ) : ℂ) * (s (eA i') : ℂ) * (√(μ (eC k')) : ℂ)
        = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
      congr 1
      field_simp
      exact div_self h3
    calc V a ↑(eA i') * (G (↑(eA i')) b ↑(eC k') * star (W c ↑(eC k')))
        = V a ↑(eA i') * (G (↑(eA i')) b ↑(eC k') * star (W c ↑(eC k'))) *
          ((((s (eA i') * √(μ (eC k')))⁻¹ : ℝ) : ℂ) * (s (eA i') : ℂ) *
            (√(μ (eC k')) : ℂ)) := by rw [h4, mul_one]
      _ = _ := by ring

end E32
