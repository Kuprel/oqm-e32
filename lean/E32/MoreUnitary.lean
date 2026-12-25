module

public import E32.DefsMore

/-!
# OQM E32, further claims: extending an orthonormal family to a unitary

An orthonormal family `g : ι → C^N` has at most `N` members, so `ι` embeds into `Fin N` by some
injective `e`, and the family extends to an orthonormal basis indexed by `Fin N`
(`Orthonormal.exists_orthonormalBasis_extension_of_card_eq` in Mathlib). The basis vectors are the
columns of a unitary `U` with `U_{b, e(x)} = g_x(b)` (`exists_unitary_extend`). This turns the
isometry of a splitting `H_B ⊇ H_{B₁} ⊗ H_{B₂}` into the local unitary of `SplitsB`.
-/

open Matrix WithLp

@[expose] public noncomputable section

namespace E32

/-- **Extension to a unitary.** An orthonormal family `g : ι → C^N` is the family of columns
`U_{·, e(x)}` of a unitary `U` on `C^N`, for some injective `e : ι → Fin N`. -/
theorem exists_unitary_extend {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → Fin N → ℂ) (hg : ∀ x y, ∑ b, star (g x b) * g y b = if x = y then 1 else 0) :
    ∃ e : ι → Fin N, Function.Injective e ∧
      ∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ b x, U b (e x) = g x b := by
  let w : ι → EuclideanSpace ℂ (Fin N) := fun x => toLp 2 (g x)
  have hinner : ∀ x y, inner ℂ (w x) (w y) = if x = y then 1 else 0 := by
    intro x y
    rw [← hg x y, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [w, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hw : Orthonormal ℂ w := orthonormal_iff_ite.2 hinner
  have hcard : Fintype.card ι ≤ N := by
    have h := hw.linearIndependent.fintype_card_le_finrank
    rwa [finrank_euclideanSpace_fin] at h
  let e : ι → Fin N := fun x => Fin.castLE hcard (Fintype.equivFin ι x)
  have he : Function.Injective e := fun x y h => by
    have h1 : Fintype.equivFin ι x = Fintype.equivFin ι y := Fin.castLE_injective hcard h
    exact (Fintype.equivFin ι).injective h1
  classical
  let v : Fin N → EuclideanSpace ℂ (Fin N) := fun j =>
    if h : ∃ x, e x = j then w h.choose else 0
  have hv : ∀ x, v (e x) = w x := by
    intro x
    simp only [v]
    split_ifs with h'
    · rw [he h'.choose_spec]
    · exact absurd ⟨x, rfl⟩ h'
  have hvs : Orthonormal ℂ ((Set.range e).domRestrict v) := by
    refine orthonormal_iff_ite.2 fun j j' => ?_
    rw [Set.domRestrict_apply, Set.domRestrict_apply]
    obtain ⟨x, hx⟩ := j.2
    obtain ⟨y, hy⟩ := j'.2
    rw [← hx, ← hy, hv, hv, hinner]
    by_cases hxy : x = y
    · have hjj : j = j' := Subtype.ext (by rw [← hx, ← hy, hxy])
      simp [hxy, hjj]
    · have hjj : j ≠ j' := by
        intro h
        apply hxy
        apply he
        rw [hx, hy, h]
      simp [hxy, hjj]
  obtain ⟨bs, hbs⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin]) hvs
  refine ⟨e, he, of fun i j => ofLp (bs j) i, ?_, fun b x => ?_⟩
  · rw [mem_unitaryGroup_iff']
    ext j j'
    have h := orthonormal_iff_ite.1 bs.orthonormal j j'
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    simp only [star_apply, of_apply, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · simp only [of_apply]
    rw [hbs (e x) ⟨x, rfl⟩, hv]

end E32
