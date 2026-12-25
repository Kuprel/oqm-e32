module

public import E32.MoreConstant
public import E32.MoreExponent
public import E32.MoreEquality
public import E32.MoreMixed
public import E32.MoreTangle
public import E32.MoreArea
public import E32.MoreRowSharp
public import E32.MoreLemma1
public import E32.MoreWitness
public import E32.MoreSchmidt

/-!
# OQM E32: the other claims of Lyu's paper (the results)

One theorem for each statement of version 2 of this package, about Liuke Lyu, "Quantum Negativity
Is Monogamous" (arXiv:2611.40361v2). The statements are at the end of `E32/Defs.lean` (re-exported
by `E32/DefsMore.lean`), and `Challenge.lean` repeats them. The proofs are in the modules
`E32/More*.lean`; each theorem here uses no axioms other than `propext`, `Classical.choice` and
`Quot.sound`.

The `n`-party generalization is left open by the paper and is not addressed.
-/

@[expose] public noncomputable section

namespace E32.MainMore

open E32

/-- Sharpness of the constant: `Φ ⊗ |0⟩_C` attains equality, with `N_A > 0` for entangled `Φ`. -/
theorem constantEquality : ConstantEquality := E32.constantEquality

/-- The maximally entangled `Φ_d ⊗ |0⟩_C` has `N_AC = 0` and `N_AB = N_A = (d - 1)/2`: an extra
instance of `ConstantEquality`, not a claim of the paper. -/
theorem maxEntangledEquality : MaxEntangledEquality := E32.maxEntangledEquality

/-- The constant `1` of Theorem 1 cannot be lowered. -/
theorem constantSharp : ConstantSharp := E32.constantSharp

/-- The family `ψ_a`: `N_AB = N_AC` and `N_AB/N_A → 1/√2` as `a → 0⁺`. -/
theorem exponentFamily : ExponentFamily := E32.exponentFamily

/-- `N_AB^α + N_AC^α ≤ N_A^α` fails for every `α < 2`. -/
theorem exponentSharp : ExponentSharp := E32.exponentSharp

/-- `N_AB^α + N_AC^α ≤ N_A^α` holds for every `α ≥ 2`. -/
theorem exponentAboveTwo : ExponentAboveTwo := E32.exponentAboveTwo

/-- The best linear relation `N_AB + N_AC ≤ √2 N_A`, with `√2` attained in the limit. -/
theorem linearRelation : LinearRelation := E32.linearRelation

/-- Equality holds exactly for `Ψ_{AB₁} ⊗ Ψ_{B₂C}` or `Ψ_{AC₁} ⊗ Ψ_{C₂B}`. -/
theorem equalityCases : EqualityCases := E32.equalityCases

/-- Mixed states: `N_AB² + N_AC² ≤ N^cr_{A|BC}(ρ)²`. -/
theorem mixedMonogamy : MixedMonogamy := E32.mixedMonogamy

/-- The residual `π_A` is nonnegative and vanishes exactly in the equality cases. -/
theorem residualTangle : ResidualTangle := E32.residualTangle

/-- The three-tangle is nonnegative and vanishes exactly on products across one cut. -/
theorem threeTangle : ThreeTangle := E32.threeTangle_spec

/-- Area-law states: with `n` Bell pairs between `A` and each of `B`, `C`, `π_A/N_A² → 1`. -/
theorem areaLawResidual : AreaLawResidual := E32.areaLawResidual

/-- Lemma 1 (row dominance) is sharp: Lyu's example gives `M_00 + M_01 = 0`. -/
theorem rowDominanceSharp : RowDominanceSharp := E32.rowDominanceSharp

/-- Lemma 1 (row dominance): `M_ii + ∑_{j ∈ S} M_ij ≥ 0` for every row `i` and every `S ∌ i`. -/
theorem rowDominance : RowDominance := E32.rowDominance

/-- `M` is symmetric, with `M_ii ≥ 0`, and copositive: `tᵀ M t ≥ 0` for every `t ≥ 0`. -/
theorem rowMatrixCopositive : RowMatrixCopositive := E32.rowMatrixCopositive

/-- The sharpened bound of "Equality": `tᵀ M t ≥ (1 - max(p, q)) ∑_i t_i² M_ii` for `t ≥ 0`. -/
theorem sharpenedCopositivity : SharpenedCopositivity := E32.sharpenedCopositivity

/-- The witness form, Eq. (2): for every pure state, Eq. (1) holds iff `N_A + Tr Wψ^{T_A} ≥ 0` for
every admissible witness `W`. -/
theorem witnessForm : WitnessForm := E32.witnessForm

/-- Eq. (3): `sᵀ M s = N_A + Tr Wψ^{T_A}` for a normalized Schmidt form, with `M` built in the
complex-conjugate Schmidt basis (see `SchmidtWitnessIdentity`). -/
theorem schmidtWitnessIdentity : SchmidtWitnessIdentity := E32.schmidtWitnessIdentity

/-- Eq. (1) is strict when `N_AB, N_AC > 0`. -/
theorem strictMonogamy : StrictMonogamy := E32.strictMonogamy

end E32.MainMore
