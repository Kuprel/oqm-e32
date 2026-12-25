# E32 · Monogamy of the squared negativity for three parties, proved in Lean

**Status: proved in Lean 4.37.1 with Mathlib v4.37.1, with Lean's module system.** In version 1
of this repository, six modules, about 1,600 lines in all, prove that every pure state of three
parties of arbitrary finite dimensions satisfies N(A|B)² + N(A|C)² ≤ N(A|BC)², where N is the
negativity. Version 2 adds the paper's other results, in nineteen more theorems: the sharpness of
the constant and of the exponent, the characterization of the equality cases, the extension to
mixed states, the corollaries on the residual tangle and the three-tangle, the area-law example,
Lemma 1 with its sharpness example, the witness form and the strictness of the inequality (see
[Version 2](#version-2-the-other-results-of-the-paper)). Their statements take about 430 lines at
the end of the statement file, and their proofs 16 new modules of about 3,700 lines. There is no
added axiom, no `native_decide` and no `sorry` outside the challenge file
[Challenge.lean](lean/Challenge.lean), and each of the twenty compared theorems depends only on
`propext`, `Classical.choice` and `Quot.sound` ([output/axioms.txt](output/axioms.txt)). The main
theorem is not new: it is Theorem 1 of Liuke Lyu's preprint "Quantum Negativity Is Monogamous"
(arXiv:2611.40361v2, 2026), the claimed proof of a conjecture of He and Vidal. This repository adds
a machine-checked proof of it, which follows Lyu's argument with some steps done differently, and
of the other results of the preprint. No earlier formalization is known: Lyu's preprint contains no
Lean code, the catalogue entry listed no Lean formalization when version 1 was made, and on 24
December 2026 neither the Palomar registry nor google-deepmind/formal-conjectures had an entry on
the monogamy of the negativity. No wider search was made. The Lean statements, the proofs and these
documents were written by Anthropic's Claude, running as Claude Code agents directed by Brett
Kuprel, and were reviewed only by other Claude agents (see [AI use](#ai-use) and
[Review](#review)).

## The question

For a state ρ of two parties X and Y, the negativity is N(X|Y) = (‖ρ^{T_X}‖₁ − 1)/2, where
ρ^{T_X} is the partial transpose on X and ‖·‖₁ is the trace norm, the sum of the singular values.
For a state it is the sum of the absolute values of the negative eigenvalues of ρ^{T_X}. Open
Quantum Problems entry [E32](https://openquantumproblems.com/p/E32) asks to prove or disprove that
every pure state ψ of three parties A, B, C of arbitrary finite dimensions satisfies

    N(A|B)² + N(A|C)² ≤ N(A|BC)²,

where N(A|B) and N(A|C) are computed on the reduced states ρ_AB and ρ_AC, and N(A|BC) on ψ
itself, across the cut between A and the pair BC.

This is a monogamy relation: a system strongly entangled with one partner cannot be strongly
entangled with another. Coffman, Kundu and Wootters made this quantitative for three qubits with
the squared concurrence. Beyond qubits the squared concurrence is no longer monogamous (Lyu cites
Ou, Phys. Rev. A 75, 034305 (2007), and Kim, Das and Sanders, Phys. Rev. A 79, 012329 (2009)). The
negativity is computable for every mixed state of any dimension, so a proof for its square gives a
computable entanglement measure with a monogamy relation in every dimension. The question belongs
to entanglement theory in quantum information and, through Audenaert's reformulation as a
block-matrix inequality (below), to matrix analysis.

Ou and Fan proved the inequality above for three qubits (2007), as Lyu reports. He and Vidal
("Disentangling theorem and monogamy for entanglement negativity", arXiv:1401.5843, Phys. Rev. A 91,
012339 (2015)) found no violation in numerical searches over random pure states of m ⊗ m ⊗ m systems
for m = 2, 3, 4, and conjectured it for pure states of arbitrary three-party systems. This account
of their paper follows the catalogue entry, whose reviewers read it in full; it was not read for
this formalization. According to Lyu, the same inequality, with the negativities normalized by d −
1, had appeared earlier for qudits in a paper of Kim, Joo and Lee (2011), and before his preprint it
was known only in special cases: 2 ⊗ 2 ⊗ 2ⁿ (Luo and Li, Ann. Phys. 362, 511 (2015)), 2 ⊗ 2 ⊗ 3
(Gao, Yan and Gao, Results Phys. 31, 104983 (2021)) and, after Audenaert reformulated it as a
block-matrix inequality, a qubit A with d_B = d_C (Audenaert, Linear Multilinear Algebra 63, 2526
(2015)). These three papers were not read for this formalization. The catalogue entry also reports
that He and Vidal tested numerically, for four qubits, the generalization N(A|B₁⋯Bₙ)² ≥ Σᵢ N(A|Bᵢ)²
to more parties; Lyu notes that his argument does not extend to it directly, so that it remains
open, and it is not addressed here. Lyu claimed a proof in all finite dimensions as Theorem 1 of
arXiv:2611.40361 (version 1 of 30 November 2026, version 2 of 4 December 2026), a preprint that has
not been peer reviewed. The catalogue lists the entry as claimed solved.

## The results

```lean
theorem E32.negativityMonogamy : E32.NegativityMonogamy

def NegativityMonogamy : Prop :=
  ∀ (dA dB dC : ℕ) (ψ : Fin dA × Fin dB × Fin dC → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 →
    negativity (reducedAB ψ) ^ 2 + negativity (reducedAC ψ) ^ 2 ≤ negativity (pureState ψ) ^ 2
```

The definitions and the statement are in [lean/E32/Defs.lean](lean/E32/Defs.lean).
[lean/Challenge.lean](lean/Challenge.lean) repeats them byte for byte and states the theorem with
`sorry`; [lean/E32/Main.lean](lean/E32/Main.lean) proves it, and
[lean/Solution.lean](lean/Solution.lean) imports Main (and MainMore, for version 2). The
definitions, with their implicit and instance arguments left out:

```lean
def traceNorm (M : Matrix m n ℂ) : ℝ :=
  ∑ i, √((isHermitian_conjTranspose_mul_self M).eigenvalues i)
def partialTranspose (ρ : Matrix (X × Y) (X × Y) ℂ) : Matrix (X × Y) (X × Y) ℂ :=
  Matrix.of fun p q => ρ (q.1, p.2) (p.1, q.2)
def negativity (ρ : Matrix (X × Y) (X × Y) ℂ) : ℝ :=
  (traceNorm (partialTranspose ρ) - 1) / 2
def pureState (ψ : A × B × C → ℂ) : Matrix (A × B × C) (A × B × C) ℂ :=
  Matrix.of fun p q => ψ p * star (ψ q)
def reducedAB (ψ : A × B × C → ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q => ∑ c, pureState ψ (p.1, p.2, c) (q.1, q.2, c)
def reducedAC (ψ : A × B × C → ℂ) : Matrix (A × C) (A × C) ℂ :=
  Matrix.of fun p q => ∑ b, pureState ψ (p.1, b, p.2) (q.1, b, q.2)
```

### How the definitions match the catalogue entry

* *A pure state of parties of finite dimensions d_A, d_B, d_C.* `ψ : Fin dA × Fin dB × Fin dC → ℂ`
  lists the amplitudes of ψ in a product basis, and `∑ x, ‖ψ x‖ ^ 2 = 1` says that ψ is a unit
  vector.
* *The trace norm ‖·‖₁.* `traceNorm M` is the sum of the square roots of the eigenvalues of `Mᴴ M`,
  that is, of the singular values of M.
* *The partial transpose ρ^{T_X}.* `partialTranspose ρ` has the entries
  ⟨x, y|ρ^{T_X}|x′, y′⟩ = ⟨x′, y|ρ|x, y′⟩, the convention of Lyu's paper.
* *The negativity N(X|Y) = (‖ρ^{T_X}‖₁ − 1)/2.* `negativity ρ` is this formula. The entry also
  describes N as the sum of the absolute values of the negative eigenvalues of the partial
  transpose; `negativity_eq_sum_neg_eigenvalues` proves this for every Hermitian ρ of trace one.
* *The state |ψ⟩⟨ψ| and the reduced states ρ_AB and ρ_AC.* `pureState ψ` has the entries
  ψ(p) conj(ψ(q)), and `reducedAB ψ` and `reducedAC ψ` are its partial traces over C and over B.
* *N(A|BC), computed on ψ itself.* `negativity (pureState ψ)`. In Lean `A × B × C` is
  `A × (B × C)`, so the partial transpose acts on A alone and the cut is A|BC.
* *The inequality.* `negativity (reducedAB ψ) ^ 2 + negativity (reducedAC ψ) ^ 2 ≤
  negativity (pureState ψ) ^ 2`, in the real numbers.

### Modelling choices and caveats

These points come from the review of the statement of Theorem 1 and from the audit (see
[Review](#review)).

* **Pure states.** A pure state is a function on `Fin dA × Fin dB × Fin dC`: a unit vector written
  in a fixed product basis. This covers every pure state of finite-dimensional parties once bases
  are chosen. If one of the dimensions is 0 there is no unit vector, and the statement holds
  vacuously.
* **The negativity of other matrices.** `negativity` is defined by the formula for every square
  matrix, so it is −1/2 for the zero matrix. The three matrices in the theorem are Hermitian of
  trace one. For such matrices the formula equals the sum of the absolute values of the negative
  eigenvalues of the partial transpose (`negativity_eq_sum_neg_eigenvalues`), and for every matrix
  of trace one it is nonnegative (`negativity_nonneg`), so squaring keeps the order.
* **Conventions.** The transpose is always taken on A, and the factor 1/2 is kept, as in the paper
  and in the entry. Rescaling N, or transposing the other party, does not change the inequality;
  this standard fact is not stated in Lean.
* **Scope.** Theorem 1 of the paper, the inequality, is the compared theorem of version 1. Version
  2 adds the paper's other results (next section). The question for more than three parties,
  which the paper leaves open, is not addressed.
* **The bound is attained.** For the Bell pair (|00⟩ + |11⟩)/√2 on AB times |0⟩ on C,
  ρ_AB^{T_A} is half the swap operator, with eigenvalues 1/2, 1/2, 1/2 and −1/2, so
  N(A|B) = 1/2; ρ_AC is the product (1/2)·1 ⊗ |0⟩⟨0|, whose partial transpose is itself, so
  N(A|C) = 0; and the two Schmidt coefficients across A|BC are 1/√2, so N(A|BC) = 1/2. So the
  hypothesis can be met, equality occurs, and the version with a strict inequality is false. The
  review of the statement proved these values in Lean in a scratch file; version 2 proves them in
  this repository, as `maxEntangledEquality` with d = 2.
* **Linter options.** [TraceNorm.lean](lean/E32/TraceNorm.lean) switches off two linters:
  `linter.unusedSectionVars` for the whole file and `linter.unusedVariables` for `neg_le_effect`.
  The statements of that file were fixed before the proofs, and some carry instance arguments, or a
  hypothesis, that their proofs do not use. No statement changes meaning. The modules of version 2
  switch off no linter.

### Version 2: the other results of the paper

Version 2 states and proves the other results of Lyu's paper, in the conventions above (a pure
state is a unit vector on `Fin dA × Fin dB × Fin dC`; N_AB, N_AC and N_A stand for
`negativity (reducedAB ψ)`, `negativity (reducedAC ψ)` and `negativity (pureState ψ)`). The
statements are the definitions after the heading "Version 2 of the package" at the end of
[lean/E32/Defs.lean](lean/E32/Defs.lean), which Challenge.lean repeats byte for byte; the theorems
are in [lean/E32/MainMore.lean](lean/E32/MainMore.lean), in the namespace `E32.MainMore`, and each
proves the proposition of the same name, capitalized (`E32.MainMore.constantEquality :
E32.ConstantEquality`, and so on). All nineteen are compared by Comparator.

Sharpness (the paragraph after Theorem 1):

* `constantEquality`: for every unit vector Φ on A × B and every d_C ≥ 1, the state Φ ⊗ |0⟩_C has
  N_AC = 0 and N_AB = N_A, so it attains equality in Theorem 1, and N_A > 0 when Φ is entangled
  (not a product). The paper says this for entangled Φ_AB.
* `maxEntangledEquality`: for the maximally entangled state Φ_d = Σ_i |ii⟩/√d with d ≥ 1, the
  state Φ_d ⊗ |0⟩_C is a unit vector with N_AC = 0 and N_AB = N_A = (d − 1)/2. This is an extra
  instance of `constantEquality`, added here; it is not one of Lyu's claims.
* `constantSharp`: the constant 1 cannot be lowered: for every c < 1 some pure state has
  c N_A² < N_AB² + N_AC².
* `exponentFamily`: the three-qubit states ψ_a = d|000⟩ + a(|101⟩ + |110⟩), d = √(1 − 2a²), are unit
  vectors with N_AB = N_AC for 0 < a < 1/√2, and N_AB/N_A → 1/√2 as a → 0⁺. Lyu cites Allen and
  Meyer for this family.
* `exponentSharp`: for every real α < 2 some three-qubit pure state has
  N_AB^α + N_AC^α > N_A^α.
* `exponentAboveTwo`: N_AB^α + N_AC^α ≤ N_A^α for every real α ≥ 2 and every pure state.
* `linearRelation`: N_AB + N_AC ≤ √2 N_A for every pure state, and along ψ_a the ratio
  (N_AB + N_AC)/N_A tends to √2.

Equality (the paragraph "Equality", new in version 2 of the paper):

* `equalityCases`: equality N_AB² + N_AC² = N_A² holds exactly when ψ = Ψ_{AB₁} ⊗ Ψ_{B₂C} for a
  splitting H_B ⊇ H_{B₁} ⊗ H_{B₂} of B, or the same with B and C exchanged (`SplitsB`, `SplitsC`).
* `strictMonogamy`: the inequality is strict when N_AB > 0 and N_AC > 0.
* `sharpenedCopositivity`: the sharpened bound tᵀ M t ≥ (1 − max(p, q)) Σ_i t_i² M_ii for the
  matrix M of Lemma 1 (below) and every t ≥ 0; the paper states it for t = s.

The conclusion of the paper:

* `mixedMonogamy`, Eq. (4): every state ρ of ABC (positive semidefinite, trace one) satisfies
  N(Tr_C ρ)² + N(Tr_B ρ)² ≤ N^cr_{A|BC}(ρ)², where the convex-roof extended negativity
  N^cr_{A|BC}(ρ) (`crenABC`, after Lee, Chi, Oh and Kim) is the infimum of Σ_k p_k N_A(ψ_k) over the
  decompositions ρ = Σ_k p_k |ψ_k⟩⟨ψ_k| into finitely many pure states.
* `residualTangle`: the residual π_A = N_A² − N_AB² − N_AC² is nonnegative, and it vanishes exactly
  in the equality cases.
* `threeTangle`: the negativity three-tangle of Ou and Fan, π = (π_A + π_B + π_C)/3, where π_B and
  π_C are the residuals of B and of C, is nonnegative and vanishes exactly when ψ is a product
  across one of the cuts A|BC, B|AC, C|AB.
* `areaLawResidual`: if A shares n Bell pairs with each of B and C (`bellPairs n`, a unit vector
  for every n), then π_A/N_A² → 1 as n grows.

Lemma 1 and the witness form. Here ψ = Σ_{i<r} s_i |u_i⟩_A |w_i⟩_BC is in Schmidt form
(`IsSchmidtForm`: s_i > 0, the u_i and the w_i orthonormal), P on AB and Q on AC satisfy
0 ≤ P, Q ≤ I, p, q ≥ 0 and p² + q² ≤ 1, and M is Lyu's matrix (`rowMatrix`):
M_ii = ⟨w_i|Z_ii|w_i⟩ and M_ij = 1/2 + Re⟨w_j|Z_ij|w_i⟩ for i ≠ j, with
Z_ij = p P_ij ⊗ I + q I ⊗ Q_ij built from the blocks P_ij = ⟨u_i|P|u_j⟩ of P and Q.

* `rowDominance`, Lemma 1 (row dominance): M_ii + Σ_{j∈S} M_ij ≥ 0 for every row i and every set
  S of indices other than i.
* `rowMatrixCopositive`: M is symmetric, M_ii ≥ 0, and M is copositive: tᵀ M t ≥ 0 for every t
  with nonnegative entries.
* `rowDominanceSharp`: Lyu's example after Lemma 1. For ψ = (|000⟩ + x|101⟩ + y|110⟩)/√2 with
  x, y ≥ 0 and x² + y² = 1, P = Q the projector onto the singlet and (p, q) = (y, x), the
  statement records the hypotheses of Lemma 1 and the values ⟨w_1|Z_01|w_0⟩ = −1/2, M_00 = 0 and
  M_01 = 0, so that Lemma 1 holds with equality for S = {1}.
* `witnessForm`, Eq. (2), the reduction of Eq. (1) to witnesses: for every pure state, Eq. (1)
  holds if and only if N_A + Tr Wψ^{T_A} ≥ 0 for every W = p P ⊗ I_C + q Q ⊗ I_B as above
  (`witnessOp`; the trace is real and written as a real part). As Theorem 1 is proved, the left
  side always holds, so the theorem adds only its right side: N_A + Tr Wψ^{T_A} ≥ 0 for every such
  W.
* `schmidtWitnessIdentity`, Eq. (3): sᵀ M s = N_A + Tr Wψ^{T_A} for a normalized ψ in Schmidt
  form, for all P, Q, p and q. The paper takes the partial transpose in the Schmidt basis of A;
  the package takes it in the computational basis, so here M is built from the blocks in the
  complex-conjugate basis ū_i. This is the Schmidt basis itself when the u_i are real, as the
  paper's |i⟩_A are in its own coordinates; with M built from the u_i themselves, the identity
  would be false under the package's convention.

#### How the statements of version 2 read the paper

These points come from the review of the version-2 statements (see [Review](#review)).

* **Where the statements are.** They are at the end of [Defs.lean](lean/E32/Defs.lean), after
  those of version 1, with the same text and in the same order as in Challenge.lean;
  [DefsMore.lean](lean/E32/DefsMore.lean) only re-exports them. Lean names an auxiliary proof
  inside a definition, such as the proof behind a numeral, after the first definition of the same
  file that needs it, and Comparator compares these names. Elaborated in a separate statement file,
  `psiExp` would get its own auxiliary proof for the numeral `2`, while in Challenge.lean it
  reuses `E32.negativity._proof_1` of version 1; so the definitions are elaborated in one file, in
  the same order, on both sides. With `set_option pp.all true`, every definition of Defs.lean,
  of version 1 and of version 2, and every auxiliary proof they use print identically from
  Challenge and from Defs.
* **The splittings.** `SplitsB ψ` writes H_B ⊇ H_{B₁} ⊗ H_{B₂} as a unitary U on B composed with an
  injective map e of the basis vectors of C^m ⊗ C^n into those of B, so that
  ψ(a, b, c) = Σ_{k,l} U_{b, e(k,l)} Ψ₁(a, k) Ψ₂(l, c) with unit vectors Ψ₁ and Ψ₂. A unitary
  composed with such a map is the same as an isometry C^m ⊗ C^n → H_B, so this is the paper's
  notion. Trivial factors (m = 1 or n = 1) are allowed; they are equality cases.
* **The convex roof.** `crenABC` is an infimum (`sInf`) over finite decompositions, where the paper
  writes a minimum. For a state the set is nonempty and bounded below, and `crenABC ρ` is at most
  the sum of every decomposition, so `mixedMonogamy` gives the paper's inequality in either
  reading.
* **The three-tangle.** π_B and π_C are `residualA` of the same state with its parties reordered
  (`focusB`, `focusC`). The negativity keeps the factor 1/2; another normalization rescales π, which
  changes neither its sign nor the states where it vanishes.
* **Ranges.** `exponentFamily` states N_AB = N_AC for 0 < a < 1/√2 and the limit as a → 0⁺; the
  other values of a are trivial or follow by symmetry. `exponentSharp` and `exponentAboveTwo` use
  real powers; for α ≤ 0, `exponentSharp` rests on Mathlib's conventions for 0^α, a degenerate case
  in the paper too. `rowDominanceSharp` requires x, y ≥ 0, which is what makes (p, q) = (y, x)
  admissible in Lemma 1.
* **More general than the paper.** `constantEquality` holds for every unit vector Φ, not only for
  entangled ones. `rowDominance` and `rowMatrixCopositive` do not need ψ to be normalized (M
  depends only on the orthonormal families u and w). `sharpenedCopositivity` holds for every t ≥ 0
  and every admissible (p, q), and `schmidtWitnessIdentity` for all P, Q, p and q.
* **Steps not stated separately.** The review classified the paper's remaining sentences as steps
  of its proofs (such as the expansion of ψ^{T_A}, Z_ji = Z_ijᴴ and the tightness relations at
  equality) or as facts it cites. The cited facts that the proofs need are proved here: the
  formula N_A = Σ_{i<j} s_i s_j (`negativity_schmidt`), the convexity of the negativity
  (`negativity_sum_le`), the witness formula of Vidal and Werner (`exists_effect`, `neg_le_effect`)
  and the equality case with one vanishing share, for which the paper cites the disentangling
  theorem of He and Vidal. The negativities of the antisymmetric state, which the paper quotes from
  Kim, Joo and Lee, are not stated.

## How the proof goes

The proof of Theorem 1 (version 1) goes as follows. Write F_i = ψ(i, ·, ·) for the rows of ψ, viewed
as d_B × d_C matrices, and s_i for their norms.

1. **Orthogonal rows** ([Schmidt.lean](lean/E32/Schmidt.lean)). A unitary U on A changes none of
   the three negativities. The partial transpose turns (U ⊗ 1) ρ (U† ⊗ 1) into
   (Ū ⊗ 1) ρ^{T_A} (Uᵀ ⊗ 1) (`partialTranspose_kron_mul_mul_kron`). As the trace norm is unitarily
   invariant, the negativity does not change (`negativity_kron_conj`). Diagonalizing ΨΨ†, where Ψ
   is ψ viewed as a
   d_A × d_B d_C matrix, gives a unitary after which the rows are orthogonal
   (`exists_rot_orthogonal`). So it is enough to treat states with orthogonal rows.
2. **A lower bound for N(A|BC)** ([Schmidt.lean](lean/E32/Schmidt.lean)). Let w_i = F_i / s_i,
   with w_i = 0 when s_i = 0. The matrix W[(j,y),(i,x)] = w_i(y) conj(w_j(x)) is a contraction when
   the rows are orthogonal (`isContraction_swapW`), and Tr(W ψ^{T_A}) = (Σ s_i)²
   (`trace_swapW_mul`). By duality, |Tr(W M)| ≤ ‖M‖₁ for every contraction W
   (`norm_trace_mul_le`), so (Σ s_i)² ≤ ‖ψ^{T_A}‖₁ (`sq_sum_weight_le_traceNorm`). As
   Σ s_i² = 1, this gives N(A|BC) ≥ ((Σ s_i)² − Σ s_i²)/2 = Σ_{i<j} s_i s_j.
3. **Witnesses** ([TraceNorm.lean](lean/E32/TraceNorm.lean), [Main.lean](lean/E32/Main.lean)).
   For every Hermitian H there is an effect P, that is, a matrix with 0 ≤ P ≤ 1, such that
   Re Tr(P H) = −(‖H‖₁ − Re Tr H)/2. The proof takes P to be the projector onto the negative
   eigenspace of H (`exists_effect`). The partial transposes of ρ_AB and ρ_AC are Hermitian of
   trace one, so there are effects P on AB and Q on AC with N(A|B) = −Re Tr(P ρ_AB^{T_A}) and
   N(A|C) = −Re Tr(Q ρ_AC^{T_A}). In terms of the rows these traces are Σ_{i,j} ⟨F_j, P_ij F_i⟩
   and Σ_{i,j} ⟨F_j, F_i Q_ijᵀ⟩. Here ⟨X, Y⟩ = Tr(Xᴴ Y), and P_ij and Q_ij are the blocks of P and
   Q (`trace_mul_partialTranspose_reducedAB`, `trace_mul_partialTranspose_reducedAC`).
4. **Row dominance** ([Blocks.lean](lean/E32/Blocks.lean)). Let P and Q be effects and p, q ≥ 0
   with p² + q² ≤ 1.
   * *Block bounds.* Since P − P² ≥ 0 (`posSemidef_sub_mul_self`),
     Σ_k ‖P_kl F‖² ≤ Re⟨F, P_ll F⟩ (`sum_blk_le`). Hence Σ_{k≠l} ‖P_kl F‖² ≤ Re⟨F, P_ll F⟩
     (`sum_erase_blk_le`), and ‖P_kl F‖² ≤ ‖F‖²/4 for k ≠ l (`blk_le_quarter`). These two bounds
     also hold for the action F ↦ F Q_klᵀ (`sum_erase_blk_right_le`, `blk_right_le_quarter`).
   * *Both effects together.* Let Z_ij F = p P_ij F + q F Q_ijᵀ. The blocks of P act from the left
     and those of Q from the right, so the two actions commute. This moves the cross term onto the
     adjoint blocks (`ip_cross`). With the bounds ‖P_ij F‖², ‖F Q_ijᵀ‖² ≤ ‖F‖²/4 and
     2 Re⟨X, Y⟩ ≤ ‖X‖² + ‖Y‖² (`two_mul_ip_le`), it gives
     ‖Z_ij F‖² ≤ ‖F‖²/4 + pq(‖P_ji F‖² + ‖F Q_jiᵀ‖²) for i ≠ j (`row_bound`).
   * *Summing.* Let T_ij = Re⟨F_j, Z_ij F_i⟩ and β_ij = pq(‖P_ji F_i‖² + ‖F_i Q_jiᵀ‖²) ≥ 0. For
     i ≠ j, the Cauchy-Schwarz inequality and the previous bound give
     T_ij² ≤ s_j²(s_i²/4 + β_ij). Since T_ij = T_ji, the same holds with i and j exchanged. The
     two bounds together give T_ij + s_i s_j/2 ≥ −(β_ij + β_ji)/2 (`pair_bound`). The block bounds
     give Σ_{j≠i} β_ij ≤ T_ii, because pq ≤ p and pq ≤ q. Adding all these inequalities
     (`nonneg_of_row_dominance`) gives (`core_inequality`)

         0 ≤ ½ Σ_{i≠j} s_i s_j + p Σ_{i,j} Re⟨F_j, P_ij F_i⟩ + q Σ_{i,j} Re⟨F_j, F_i Q_ijᵀ⟩.
5. **Conclusion** ([Main.lean](lean/E32/Main.lean)). For a normalized state with orthogonal rows,
   steps 2 to 4 give p N(A|B) + q N(A|C) ≤ N(A|BC) whenever p, q ≥ 0 and p² + q² ≤ 1
   (`weighted_le`). The negativities of ρ_AB and ρ_AC are nonnegative (`negativity_nonneg`). If
   both are 0 there is nothing to prove. Otherwise the choice
   (p, q) = (N(A|B), N(A|C)) / √(N(A|B)² + N(A|C)²) gives the inequality for states with orthogonal
   rows (`monogamy_of_orthogonal`). Step 1 removes the assumption on the rows
   (`negativityMonogamy`).

The trace-norm library ([TraceNormAux.lean](lean/E32/TraceNormAux.lean),
[TraceNorm.lean](lean/E32/TraceNorm.lean)) supplies the trace-norm facts that steps 1 to 3 use,
starting from Mathlib's spectral theorem. The spectral theorem for Mᴴ M gives a singular value
decomposition (`exists_svd`). From it, and the fact that the diagonal entries of a contraction have
modulus at most 1, the trace norm is the largest value of |Tr(W M)| over contractions W
(`norm_trace_mul_le`, `exists_contraction_trace_eq`). The triangle inequality, homogeneity and
invariance under unitaries follow. For a Hermitian H, ‖H‖₁ = Σ |λ_i| (`traceNorm_hermitian`).
Main.lean derives `negativity_eq_sum_neg_eigenvalues` from this.

### Compared with the paper

* Lyu writes ψ in Schmidt form, with s_i > 0 and orthonormal w_i. Here a unitary on A makes the
  rows orthogonal, and rows of norm zero are allowed: the normalized row w_i of step 2 is then 0.
  Steps 3 and 4 work with the rows F_i = s_i w_i themselves and never divide by the s_i.
* Lyu uses the formula N(A|BC) = Σ_{i<j} s_i s_j. Only the lower bound is needed, and it is proved
  here with the explicit contraction of step 2. Version 2 proves the formula
  (`negativity_schmidt`).
* Lyu writes each negativity as a maximum over effects, and the square root as a maximum over unit
  vectors. Only the attained halves are used here: the effects of step 3 and the explicit weights
  of step 5. The other half for effects is proved (`neg_le_effect`); the proof of Theorem 1 does
  not use it, and version 2 does.
* Lyu proves row dominance (his Lemma 1): M_ii + Σ_{j∈S} M_ij ≥ 0 for every set S of indices
  other than i. The proof uses the bound M_ij ≥ −b_j, and he deduces that M is copositive using
  the sets of negative entries. Here the proof works with the rows F_i = s_i w_i, not with M. It
  uses the Cauchy-Schwarz bound in row i and in row j together (`pair_bound`), bounding each
  off-diagonal term below by −(β_ij + β_ji)/2 (step 4). Here β_ij is Lyu's b_j for row i,
  multiplied by s_i². The sum of these bounds is controlled by the diagonal terms, as in his
  Lemma 1. The proof of Theorem 1 never defines M and does not use the lemma for every set S. But
  `core_inequality` holds for every family of rows F_i with norms s_i, and taking F_i = t_i w_i,
  with Lyu's unit vectors w_i and any t_i ≥ 0, gives tᵀ M t ≥ 0: it contains the copositivity of
  M. Version 2 defines M (`rowMatrix`) and derives Lemma 1 itself from the same row bound.

### The proofs of version 2

* **Tools** ([MoreBasic](lean/E32/MoreBasic.lean), [MoreUnitary](lean/E32/MoreUnitary.lean)).
  Writing ψ^{T_A} as a sum of rank-one matrices gives ‖ψ^{T_A}‖₁ ≤ (Σ_k s_k)² for the row norms
  s_k; with the lower bound of step 2, N_A = ((Σ_k s_k)² − 1)/2 for orthogonal rows. Conjugation by
  an isometry on B does not change the negativity, exchanging B and C exchanges N_AB and N_AC, and
  N_A = 0 exactly for products across A|BC. An orthonormal family extends to a unitary.
* **Sharpness** ([MoreSplit](lean/E32/MoreSplit.lean), [MoreConstant](lean/E32/MoreConstant.lean),
  [MoreExponent](lean/E32/MoreExponent.lean)). For a split state the partial transposes are, up
  to isometries, Kronecker products, and the trace norm is multiplicative on them; this gives
  N_AC = 0 and N_AB = N_A, and Φ ⊗ |0⟩ is a split state. For ψ_a, N_A = √2 a d exactly; the singlet
  projector is a witness giving N_AB ≥ a d − a²/2, Theorem 1 gives N_AB ≤ N_A/√2, and the squeeze
  gives the limit, from which the statements on α and on the linear relation follow.
* **Equality** ([MoreTight](lean/E32/MoreTight.lean), [MorePurify](lean/E32/MorePurify.lean),
  [MoreEquality](lean/E32/MoreEquality.lean)). At the optimal witnesses the core form of step 4
  equals N_A − p N_AB − q N_AC, which is 0 at equality. With one vanishing share, every term of the
  row decomposition must vanish; the resulting relations between the rows give, by diagonalizing
  Σ_k F_kᴴ F_k and extending an orthonormal family to a unitary, the split form (this is the case
  the paper takes from He and Vidal). With both shares positive, Lyu's sharpened row bound forces
  the diagonal terms to vanish, and his relations for U = P_ij and V = Q_ij give a contradiction.
* **Mixed states and tangles** ([MoreMixed](lean/E32/MoreMixed.lean),
  [MoreTangle](lean/E32/MoreTangle.lean), [MoreArea](lean/E32/MoreArea.lean)). Convexity of the
  negativity and Theorem 1 bound every decomposition, and the spectral decomposition shows that
  the infimum is over a nonempty set. A vanishing three-tangle forces one of N_A, N_B, N_C to
  vanish, hence a product across that cut; a product is a trivial split state for each party. For
  n Bell pairs, N_A = (4ⁿ − 1)/2 and N_AB = N_AC = (2ⁿ − 1)/2, so π_A/N_A² = 1 − 2/(2ⁿ + 1)².
* **Lemma 1 and the witness form** ([MoreLemma1](lean/E32/MoreLemma1.lean),
  [MoreRowSharp](lean/E32/MoreRowSharp.lean), [MoreWitness](lean/E32/MoreWitness.lean),
  [MoreSchmidt](lean/E32/MoreSchmidt.lean)). The blocks of P in the Schmidt basis are the blocks of
  the effect (V ⊗ I)ᴴ P (V ⊗ I), where V has the columns u_i, so the row bound of
  [Blocks.lean](lean/E32/Blocks.lean) gives Lyu's steps (a) to (c), Lemma 1, copositivity and the
  sharpened bound. Lyu's example is a finite computation over qubits. Eq. (2) follows from the
  witnesses of step 3, `neg_le_effect` and the unit vector along (N_AB, N_AC). For Eq. (3), a
  unitary on A turns the Schmidt form into orthogonal rows, which gives N_A = Σ_{i<j} s_i s_j
  (`negativity_schmidt`), and the row formulas of Main.lean give the trace. Strictness follows from
  the equality cases.
* [MainMore](lean/E32/MainMore.lean) collects the nineteen theorems.

## Files

| Module | Content |
|---|---|
| [Defs](lean/E32/Defs.lean) | the definitions and the statement `NegativityMonogamy`; at the end, the statements of version 2 |
| [TraceNormAux](lean/E32/TraceNormAux.lean) | singular value decomposition, spectral theorem in matrix form |
| [TraceNorm](lean/E32/TraceNorm.lean) | contractions, duality, invariance, Hermitian matrices, `exists_effect` |
| [Blocks](lean/E32/Blocks.lean) | Hilbert-Schmidt inner product, block bounds for effects, `core_inequality` |
| [Schmidt](lean/E32/Schmidt.lean) | local unitaries, orthogonal rows, `sq_sum_weight_le_traceNorm` |
| [Main](lean/E32/Main.lean) | trace formulas, `weighted_le`, `negativityMonogamy`, the eigenvalue check |
| [DefsMore](lean/E32/DefsMore.lean) | re-exports Defs, where the statements of version 2 are |
| [MoreBasic](lean/E32/MoreBasic.lean) | N_A for orthogonal rows, isometries on B, exchange of B and C, products |
| [MoreSplit](lean/E32/MoreSplit.lean) | split states attain equality |
| [MoreConstant](lean/E32/MoreConstant.lean) | `constantEquality`, `maxEntangledEquality`, `constantSharp` |
| [MoreExponent](lean/E32/MoreExponent.lean) | the family ψ_a, `exponentFamily`, `exponentSharp`, `exponentAboveTwo`, `linearRelation` |
| [MoreUnitary](lean/E32/MoreUnitary.lean) | extending an orthonormal family to a unitary |
| [MoreTight](lean/E32/MoreTight.lean) | when the row-dominance bound is tight |
| [MorePurify](lean/E32/MorePurify.lean) | from the tight relations to the split form |
| [MoreEquality](lean/E32/MoreEquality.lean) | `equalityCases` |
| [MoreMixed](lean/E32/MoreMixed.lean) | convexity of the negativity, `mixedMonogamy` |
| [MoreTangle](lean/E32/MoreTangle.lean) | `residualTangle`, the three-tangle |
| [MoreRowSharp](lean/E32/MoreRowSharp.lean) | `rowDominanceSharp` |
| [MoreArea](lean/E32/MoreArea.lean) | Bell pairs, `areaLawResidual` |
| [MoreLemma1](lean/E32/MoreLemma1.lean) | `rowDominance`, `rowMatrixCopositive`, `sharpenedCopositivity` |
| [MoreWitness](lean/E32/MoreWitness.lean) | `witnessForm` |
| [MoreSchmidt](lean/E32/MoreSchmidt.lean) | `negativity_schmidt`, `schmidtWitnessIdentity`, `strictMonogamy` |
| [MainMore](lean/E32/MainMore.lean) | the nineteen theorems of version 2, in the namespace `E32.MainMore` |
| [Challenge](lean/Challenge.lean) | the definitions of Defs and the twenty theorems, with `sorry` |
| [Solution](lean/Solution.lean) | imports Main and MainMore, which prove the theorems |

The `lean/` directory follows the layout of the [Palomar](https://palomar-registry.org) registry:
Challenge.lean, Solution.lean, [comparator.json](lean/comparator.json) and
[formalization.yaml](lean/formalization.yaml), which records the sources, the authorship and the
AI use. [lean/build.sh](lean/build.sh) builds the package without Lake, and
[.github/workflows/palomar-preflight.yml](.github/workflows/palomar-preflight.yml) runs Palomar's
mechanical verification in GitHub Actions.

## Checking the proof

**With Lake.** With Lean 4.37.1 (through [elan](https://github.com/leanprover/elan);
`lean/lean-toolchain` selects it), run in `lean/`:

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

`lake-manifest.json` pins Mathlib at tag v4.37.1 (commit `58f6e1ab`). `lake build` builds the
library `E32` and the modules `Challenge` and `Solution`. `lake comparator`, configured by
[lean/comparator.json](lean/comparator.json), checks that each of the twenty theorems listed there
(`E32.negativityMonogamy` and the nineteen theorems `E32.MainMore.*`) of Challenge.lean, which
imports only Mathlib, is proved in Solution.lean with the same statement and the same definitions,
using no axioms other than `propext`, `Quot.sound` and `Classical.choice`. It needs Linux and
bubblewrap (`bwrap`). Palomar's verification runs the same check and also replays
the proof in the independent kernel con-ron.

**Without Lake.** [lean/build.sh](lean/build.sh) builds the package with plain `lean` against a
prebuilt Mathlib v4.37.1. It compiles every module in dependency order with warnings counted as
errors (Challenge.lean may print only the warnings for its deliberate `sorry`s); it checks that the
twenty compared theorems have the types of their statements, prints their axioms and those of the
check lemma `negativity_eq_sum_neg_eigenvalues` and of eight main steps of the proof of Theorem 1,
and fails unless they are among `propext`, `Classical.choice` and `Quot.sound`; and it replays
every module in Lean's kernel with `leanchecker`. Set `LEAN` to a
Lean 4.37.1 binary and `PKG` to a directory of built Lake packages; the defaults are paths on the
author's build machine.

**Palomar preflight.** `gh workflow run palomar-preflight.yml -f commit=<sha> -f request_id=<id>`,
with a full 40-character commit and an id of 12 lowercase letters and digits, runs Palomar's
mechanical verification (PalomarSubmission at commit `063828e4`) on this repository. A preflight is
advisory and is not a submission.

**What has been run.**

On version 1:

* On the Lean 4.33.0 version, before the port: a separate audit agent rebuilt the package from a
  clean copy with warnings as errors, found that `E32.negativityMonogamy` depends only on
  `propext`, `Classical.choice` and `Quot.sound`, and replayed every module with `leanchecker`.
* On this Lean 4.37.1 version, on 24 December 2026: every module was compiled in dependency order
  with warnings as errors (Challenge.lean printed only the warning for its `sorry`), and the axioms
  were printed, with the compile tools of the proof campaign, which call the same `lean` binary with
  the same options as build.sh. A further check found that the E32 declarations reachable from the
  statement have identical hashes in the environments of Challenge and of Solution, a local
  stand-in for Comparator.
* On this Lean 4.37.1 version, later on 24 December 2026 (Pacific time), a clean-room check: a
  local script copied the eight .lean files of `lean/` into a new empty directory, scanned them
  for forbidden constructs (none was found), compiled every module with warnings as errors
  (Challenge.lean was allowed only the warning for its `sorry`), printed the axioms of
  `E32.negativityMonogamy` through Solution (`propext`, `Classical.choice` and `Quot.sound`), and
  replayed all eight modules (E32.Defs, E32.TraceNormAux, E32.TraceNorm, E32.Blocks, E32.Schmidt,
  E32.Main, Challenge and Solution) in Lean's kernel with leanchecker 4.37.1. Everything passed.
  The records of these runs were in output/ in version 1; version 2 replaced them.

On version 2, on 25 December 2026:

* After the statements of version 2 were moved to the end of Defs.lean, every module was compiled
  again in dependency order with warnings as errors. With `set_option pp.all true`, the 56
  definitions of Defs.lean (7 of version 1 and 49 of version 2) and the five auxiliary proofs they
  use (`E32.traceNorm._proof_1`, `E32.negativity._proof_1`, `E32.withZeroC._proof_1`,
  `E32.psiExp._proof_1`, `E32.threeTangle._proof_1`) were printed once from a file importing
  Challenge and once from a file importing `E32.Defs`; the outputs were identical. The twenty
  compared theorems, printed with `pp.all` from Challenge and from Solution, also had identical
  types. These two checks are local stand-ins for Comparator. The file that build.sh writes for its
  axiom check (twenty `example` lines checking the types of the compared theorems, and 29
  `#print axioms` lines) was run once with plain `lean` against these compiled modules, outside
  build.sh: it compiled, and every name depends only on `propext`, `Classical.choice` and
  `Quot.sound`. build.sh itself was not run.
* A clean-room check, with a local script of the same kind as for version 1: it copied the .lean
  files of `lean/` into a new empty directory, scanned them for forbidden constructs, compiled every
  module with warnings as errors (Challenge.lean was allowed only the warnings for its `sorry`s),
  printed the axioms of the twenty compared theorems through Solution, and replayed every module in
  Lean's kernel with leanchecker 4.37.1. Everything passed. The reports are
  [output/build.txt](output/build.txt), [output/axioms.txt](output/axioms.txt) and
  [output/replay.txt](output/replay.txt); the files they checked are those of this version.
* `lake comparator` has not been run locally; Palomar's verification runs it.

## Review

All reviewers were AI agents, run separately from the agents that wrote the proofs. No human
expert has reviewed the statements or the proofs. By Lyu's account his proof was found with Claude
Opus 5.5 and Gemini, so the Claude agents that reviewed the statements here are not independent of
a system that helped produce the argument. The kernel check of the proofs does not depend on them;
the reading of the statements does. The checks below are in scratch files that are not part of
this repository, except the reports in [output/](output).

* **Statement review**, before the proofs were written. The index conventions were checked by
  `rfl` against the paper's ⟨i,k|ρ^{T_A}|j,l⟩ = ⟨j,k|ρ|i,l⟩ and against the formulas for |ψ⟩⟨ψ|,
  ρ_AB and ρ_AC. `traceNorm M` was proved equal to the trace of the square root of `Mᴴ M` given by
  the continuous functional calculus. The Bell-pair example above was proved. A Python copy of the
  definitions gave the known values for the antisymmetric state, the GHZ and W states and the
  family ψ_a of the paper. It found no violation beyond rounding on 3,840 random states of
  dimensions 1 to 4.
* **Audit**, after the proofs. Besides the clean build, the axiom check and the kernel replay
  above, the audit checked every definition against the paper and read every docstring and
  comment. It also checked small cases in Lean:
  * the trace norms of the 3 × 3 identity (3), of diag(1, −1) (2), of the matrix with rows (0, 1)
    and (0, 0) (1), and of the row (3, 4) and its transpose (5 each);
  * a product state, whose negativities are all 0;
  * the GHZ state, with N(A|B) = 0 and N(A|BC) = 1/2.

  A Python mirror of the definitions found no violation beyond rounding on 1,600 random states of
  dimensions 1 to 4.
* **Port.** The audit's Lean checks passed again on the Lean 4.37.1 version.
* **Statements of version 2.** The agent that proved the results of version 2 also wrote their
  statements. A separate agent reviewed them against the LaTeX source of the paper and the
  catalogue entry, in two rounds: eleven statements first, then the eight added later, with the
  first eleven checked to be unchanged. It checked conventions by `rfl` in Lean (the order of the
  parties in ψ_a, `focusB`, `focusC`), checked that each theorem has exactly the stated type and
  depends only on the three standard axioms, compiled the paper's step from Eq. (3) and
  copositivity to the right side of Eq. (2) from the Lean statements themselves, and tested Eq. (3)
  numerically under both conventions for the partial transpose (which showed that M must be built
  in the conjugate basis under the package's convention). Both rounds found every statement
  faithful; the differences from the paper it noted are those listed under
  [How the statements of version 2 read the paper](#how-the-statements-of-version-2-read-the-paper).
  It did not have He and Vidal's paper, so `SplitsB` was checked against Lyu's wording.

## The port to Lean 4.37.1

The proof was first written and audited for Lean 4.33.0 and Mathlib v4.33.0, then ported to Lean
4.37.1, Mathlib v4.37.1 and the module system (Palomar requires Lean v4.35.0-rc2 or later and the
module system). The port changed no definition and no statement. Apart from the module-system header
lines and some docstrings, the port left Defs.lean unchanged, and a script generated
Challenge.lean from it.
The port made two kinds of change in the proofs. It replaced `if_pos`, `if_neg`, `if_true` and
`if_false`, which Lean 4.37.1 deprecates, by their successors. It also wrote `Matrix.mul_apply` and
`Matrix.one_apply` in full, because under `open Matrix` the bare names now refer to new root-level
lemmas of Mathlib.

## Credits

The theorem and the strategy of the proof are due to Liuke Lyu ("Quantum Negativity Is Monogamous",
arXiv:2611.40361v2). The conjecture in arbitrary dimensions is due to Huan He and Guifré Vidal
(arXiv:1401.5843), who gave numerical evidence for it; according to Lyu, the same inequality, with
the negativities normalized by d − 1, appeared earlier for qudits in Kim, Joo and Lee ("Constraint
on teleportation over multipartite pure states", Eur. Phys. J. D 65, 593 (2011)), and Ou and Fan
proved it for three qubits ("Monogamy inequality in terms of negativity for three-qubit states",
Phys. Rev. A 75, 062308 (2007)), where they also defined the negativity three-tangle. The negativity
is that of Vidal and Werner ("Computable measure of entanglement", Phys. Rev. A 65, 032314 (2002)).
Version 2 also uses, as Lyu does, the family ψ_a that he credits to Allen and Meyer ("Polynomial
Monogamy Relations for Entanglement Negativity", Phys. Rev. Lett. 118, 080402 (2017)) and the
convex-roof extended negativity of Lee, Chi, Oh and Kim (Phys. Rev. A 68, 062304 (2003)); the
equality case with one vanishing share, for which Lyu cites the disentangling theorem of He and
Vidal, is proved directly. These papers were not read for this formalization. Lyu's paper states
that its theorem and proof were developed in collaboration with Claude Opus 5.5 (Anthropic) and
Gemini (Google).

The trace-norm library ([TraceNormAux.lean](lean/E32/TraceNormAux.lean),
[TraceNorm.lean](lean/E32/TraceNorm.lean)) was written for this campaign of formalizations of Open
Quantum Problems entries and is shared with the formalization of entry E36
([Kuprel/oqm-e36](https://github.com/Kuprel/oqm-e36), a different result, prepared for a separate
Palomar submission); the two copies of these files have the same statements and proofs, in the
namespaces E32 and E36. Some of its lemmas, such as `exists_schmidt`, are not used here, and others,
such as `traceNorm_kronecker`, `traceNorm_vecMulVec` and `neg_le_effect`, are used only by the
proofs of version 2. The diagonalization step of `exists_rot_orthogonal` adapts the theorem
`schmidt` of
[lean/math/Purifier.lean](https://github.com/Kuprel/quantum/blob/308d3b7d97d42898c6716e79e3217bc2d33fdb50/lean/math/Purifier.lean)
in Brett Kuprel's own Lean library [Kuprel/quantum](https://github.com/Kuprel/quantum), as a comment
in [Schmidt.lean](lean/E32/Schmidt.lean) says; nothing else is taken from that library, which
contains no statement or proof of the negativity inequality. The layout follows the [Palomar
template](https://github.com/PalomarRegistry/PalomarTemplate).

## AI use

Brett Kuprel directed the work. Anthropic's Claude, running as Claude Code agents (the models
claude-opus-5-6 and claude-opus-5-5), wrote the Lean statement, the proofs, the port to Lean 4.37.1
and the documents of this repository, including this README and formalization.yaml. The review of
the statement and the audit were done by separate Claude agents. Version 2 was made on 25 December
2026 by Claude Code agents running claude-opus-5-5: one agent stated and proved the new results, in
three rounds requested by the coordinating session, without changing any definition or statement of
version 1; a separate agent reviewed the new statements; and a packaging agent moved the new
definitions, unchanged, to the end of Defs.lean, added the theorems to Challenge.lean, Solution.lean
and comparator.json, corrected the docstrings and the parts of this README and of formalization.yaml
that the new results had made false, extended build.sh and ran the checks listed for version 2. No
human expert has reviewed the statements, the proofs or the documents.

## License

[Apache License 2.0](LICENSE). The cited papers keep their own licences.
