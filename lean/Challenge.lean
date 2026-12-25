module

public import Mathlib

/-!
# Challenge: monogamy of the squared negativity for three parties (OQM E32)

He and Vidal (arXiv:1401.5843) conjectured that every pure state `ψ` of three parties `A`, `B`,
`C` of arbitrary finite dimensions satisfies `N(A|B)² + N(A|C)² ≤ N(A|BC)²`. Here `N` is the
negativity `N(X|Y) = (‖ρ^{T_X}‖₁ - 1) / 2`, computed on the reduced states `ρ_AB` and `ρ_AC` and,
across the cut `A|BC`, on `|ψ⟩⟨ψ|` itself.

The definitions below are copied without change from `E32/Defs.lean`. This file adds the theorem
`E32.negativityMonogamy`, stated with `sorry`: the `sorry` marks the statement to be proved and is
not a proof. `Solution.lean` imports the proof in `E32/Main.lean`, and Comparator checks that the
two statements, and the definitions they use, agree. The claimed proof is due to Liuke Lyu
(arXiv:2611.40361v2), whose Theorem 1 is this inequality.

Version 2 of this package adds the definitions after the heading "Version 2 of the package", which
state the paper's other claims and one extra instance, and nineteen theorems about them in the
namespace `E32.MainMore`, also stated with `sorry`. `Solution.lean` imports their proofs in
`E32/MainMore.lean`.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace E32

/-- The trace norm `‖M‖₁ = Tr √(Mᴴ M)`: the sum of the singular values of `M`, which are the square
roots of the eigenvalues of `Mᴴ M`. -/
def traceNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n ℂ) : ℝ :=
  ∑ i, √((isHermitian_conjTranspose_mul_self M).eigenvalues i)

/-- The partial transpose on the first party: `⟨x, y| ρ^{T_X} |x', y'⟩ = ⟨x', y| ρ |x, y'⟩`. -/
def partialTranspose {X Y : Type*} (ρ : Matrix (X × Y) (X × Y) ℂ) : Matrix (X × Y) (X × Y) ℂ :=
  Matrix.of fun p q => ρ (q.1, p.2) (p.1, q.2)

/-- The negativity `N(X|Y) = (‖ρ^{T_X}‖₁ - 1) / 2` of a bipartite state. -/
def negativity {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ρ : Matrix (X × Y) (X × Y) ℂ) : ℝ :=
  (traceNorm (partialTranspose ρ) - 1) / 2

variable {A B C : Type*}

/-- The matrix `|ψ⟩⟨ψ|`, which is the projector onto `ψ` when `ψ` is a unit vector. As `A × B × C`
is `A × (B × C)`, it is a bipartite matrix across the cut `A|BC`. -/
def pureState (ψ : A × B × C → ℂ) : Matrix (A × B × C) (A × B × C) ℂ :=
  Matrix.of fun p q => ψ p * star (ψ q)

/-- The reduced state `ρ_AB = Tr_C |ψ⟩⟨ψ|`. -/
def reducedAB [Fintype C] (ψ : A × B × C → ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q => ∑ c, pureState ψ (p.1, p.2, c) (q.1, q.2, c)

/-- The reduced state `ρ_AC = Tr_B |ψ⟩⟨ψ|`. -/
def reducedAC [Fintype B] (ψ : A × B × C → ℂ) : Matrix (A × C) (A × C) ℂ :=
  Matrix.of fun p q => ∑ b, pureState ψ (p.1, b, p.2) (q.1, b, q.2)

/-- **OQM E32.** The squared negativity is monogamous on every pure state of three parties of
arbitrary finite dimensions: `N(A|B)² + N(A|C)² ≤ N(A|BC)²`. -/
def NegativityMonogamy : Prop :=
  ∀ (dA dB dC : ℕ) (ψ : Fin dA × Fin dB × Fin dC → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 →
    negativity (reducedAB ψ) ^ 2 + negativity (reducedAC ψ) ^ 2 ≤ negativity (pureState ψ) ^ 2

/-! ## Version 2 of the package: the paper's other claims

The statements below were added in version 2 of this package, after those of version 1. They have
the same text and the same order in `E32/Defs.lean` and in `Challenge.lean`, so that Lean
elaborates them identically in both files: Lean names an auxiliary proof inside a definition
(such as the proof behind a numeral) after the first definition of the file that needs it, and
Comparator compares these names. `E32/DefsMore.lean` only re-exports them, and
`E32/MainMore.lean` proves one theorem for each proposition.

They state the other claims of Liuke Lyu, "Quantum Negativity Is Monogamous"
(arXiv:2611.40361v2), in the conventions of version 1 (`negativity`, `pureState`, `reducedAB`,
`reducedAC`; a pure state is a unit vector on `Fin dA × Fin dB × Fin dC`).

* Sharpness of the constant (after Theorem 1): `ConstantEquality` and `ConstantSharp`; and
  `MaxEntangledEquality`, the instance of `ConstantEquality` for the maximally entangled state,
  which is an extra and not a claim of the paper.
* Sharpness of the exponent (after Theorem 1): `ExponentFamily`, `ExponentSharp`,
  `ExponentAboveTwo`, `LinearRelation`.
* The equality cases (paragraph "Equality", new in v2): `EqualityCases`.
* The mixed-state extension with the convex-roof extended negativity ("Conclusion"):
  `MixedMonogamy`.
* The corollaries on the residual tangle and the negativity three-tangle ("Conclusion"):
  `ResidualTangle`, `ThreeTangle`.
* The residual in area-law states ("Conclusion"): `AreaLawResidual`.
* The sharpness of Lemma 1, row dominance (after Lemma 1): `RowDominanceSharp`.
* Lemma 1 itself (`RowDominance`), the copositivity of `M` that it implies
  (`RowMatrixCopositive`) and its sharpened form from "Equality" (`SharpenedCopositivity`), the
  quadratic form Eq. (3) (`SchmidtWitnessIdentity`), the witness form Eq. (2) (`WitnessForm`), and
  the strictness of Eq. (1) when both shares are positive (`StrictMonogamy`).

The paper's remark that its argument does not extend directly to more than three parties leaves the
`n`-party monogamy open; it is not stated here.
-/

open Filter Topology

/-! ### Sharpness of the constant -/

/-- The vector `Φ` on `A × B` is a product `α ⊗ β`. A unit vector that is not a product is
entangled. -/
def IsProductAB {dA dB : ℕ} (Φ : Fin dA × Fin dB → ℂ) : Prop :=
  ∃ (α : Fin dA → ℂ) (β : Fin dB → ℂ), ∀ a b, Φ (a, b) = α a * β b

/-- The state `Φ_AB ⊗ |0⟩_C` on `Fin dA × Fin dB × Fin (dC + 1)`. -/
def withZeroC {dA dB : ℕ} (dC : ℕ) (Φ : Fin dA × Fin dB → ℂ) :
    Fin dA × Fin dB × Fin (dC + 1) → ℂ :=
  fun x => if x.2.2 = 0 then Φ (x.1, x.2.1) else 0

/-- Lyu, after Theorem 1: "Theorem 1 is sharp in both its constant and its exponent. The
state `ψ = Φ_AB ⊗ |0⟩_C`, with `Φ_AB` entangled, has `N_AC = 0` and `N_AB = N_A`." For every unit
vector `Φ` on `A × B` (any dimensions, any `d_C ≥ 1`) the state `Φ ⊗ |0⟩` has `N_AC = 0` and
`N_AB = N_A`, so it attains equality in Theorem 1; and if `Φ` is entangled, `N_A > 0`. -/
def ConstantEquality : Prop :=
  ∀ (dA dB dC : ℕ) (Φ : Fin dA × Fin dB → ℂ), ∑ x, ‖Φ x‖ ^ 2 = 1 →
    negativity (reducedAC (withZeroC dC Φ)) = 0 ∧
    negativity (reducedAB (withZeroC dC Φ)) = negativity (pureState (withZeroC dC Φ)) ∧
    negativity (reducedAB (withZeroC dC Φ)) ^ 2 + negativity (reducedAC (withZeroC dC Φ)) ^ 2 =
      negativity (pureState (withZeroC dC Φ)) ^ 2 ∧
    (¬ IsProductAB Φ → 0 < negativity (pureState (withZeroC dC Φ)))

/-- The maximally entangled state `Φ_d = ∑_i |i⟩|i⟩ / √d` of two parties of dimension `d`. -/
def maxEnt (d : ℕ) : Fin d × Fin d → ℂ :=
  fun x => if x.1 = x.2 then (((√(d : ℝ))⁻¹ : ℝ) : ℂ) else 0

/-- The equality case of `ConstantEquality` for the maximally entangled state `Φ_d` in every
dimension `d ≥ 1`: `ψ = Φ_d ⊗ |0⟩_C` is a unit vector with `N_AC = 0` and
`N_AB = N_A = (d - 1) / 2`. -/
def MaxEntangledEquality : Prop :=
  ∀ d dC : ℕ, 0 < d →
    ∑ x, ‖withZeroC dC (maxEnt d) x‖ ^ 2 = 1 ∧
    negativity (reducedAC (withZeroC dC (maxEnt d))) = 0 ∧
    negativity (reducedAB (withZeroC dC (maxEnt d))) = ((d : ℝ) - 1) / 2 ∧
    negativity (pureState (withZeroC dC (maxEnt d))) = ((d : ℝ) - 1) / 2

/-- The constant `1` of Theorem 1 cannot be lowered: for every `c < 1` some pure state of three
parties violates `N_AB² + N_AC² ≤ c N_A²`. -/
def ConstantSharp : Prop :=
  ∀ c : ℝ, c < 1 → ∃ (dA dB dC : ℕ) (ψ : Fin dA × Fin dB × Fin dC → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 ∧
    c * negativity (pureState ψ) ^ 2 < negativity (reducedAB ψ) ^ 2 + negativity (reducedAC ψ) ^ 2

/-! ### Sharpness of the exponent -/

/-- The three-qubit state `ψ_a = d|000⟩ + a(|101⟩ + |110⟩)` with `d = √(1 - 2a²)`, which is a unit
vector for `2a² ≤ 1`. -/
def psiExp (a : ℝ) : Fin 2 × Fin 2 × Fin 2 → ℂ :=
  fun x => if x = (0, 0, 0) then ((√(1 - 2 * a ^ 2) : ℝ) : ℂ)
    else if x = (1, 0, 1) ∨ x = (1, 1, 0) then (a : ℂ) else 0

/-- Lyu, after Theorem 1: "The three-qubit states `ψ_a = d|000⟩ + a(|101⟩ + |110⟩)` have
`N_AB = N_AC` and `N_AB/N_A → 1/√2` as `a → 0`." Here `a > 0` with `2a² < 1` and
`d = √(1 - 2a²)`. -/
def ExponentFamily : Prop :=
  (∀ a : ℝ, 0 < a → 2 * a ^ 2 < 1 →
    ∑ x, ‖psiExp a x‖ ^ 2 = 1 ∧
    negativity (reducedAB (psiExp a)) = negativity (reducedAC (psiExp a))) ∧
  Tendsto (fun a => negativity (reducedAB (psiExp a)) / negativity (pureState (psiExp a)))
    (𝓝[>] 0) (𝓝 (1 / √2))

/-- Lyu, after Theorem 1: "Hence `N_AB^α + N_AC^α ≤ N_A^α` fails for every `α < 2`": for every real
`α < 2` some pure state of three qubits has `N_AB^α + N_AC^α > N_A^α` (real powers). -/
def ExponentSharp : Prop :=
  ∀ α : ℝ, α < 2 → ∃ ψ : Fin 2 × Fin 2 × Fin 2 → ℂ, ∑ x, ‖ψ x‖ ^ 2 = 1 ∧
    negativity (pureState ψ) ^ α < negativity (reducedAB ψ) ^ α + negativity (reducedAC ψ) ^ α

/-- Lyu, after Theorem 1: "for `α ≥ 2` it follows from Eq. (1), since `N_AB, N_AC ≤ N_A`". -/
def ExponentAboveTwo : Prop :=
  ∀ α : ℝ, 2 ≤ α → ∀ (dA dB dC : ℕ) (ψ : Fin dA × Fin dB × Fin dC → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 →
    negativity (reducedAB ψ) ^ α + negativity (reducedAC ψ) ^ α ≤ negativity (pureState ψ) ^ α

/-- Lyu, after Theorem 1: "In particular, the best linear relation is `N_AB + N_AC ≤ √2 N_A`, by
Eq. (1) and the Cauchy-Schwarz inequality, with the constant attained in the same limit." -/
def LinearRelation : Prop :=
  (∀ (dA dB dC : ℕ) (ψ : Fin dA × Fin dB × Fin dC → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 →
    negativity (reducedAB ψ) + negativity (reducedAC ψ) ≤ √2 * negativity (pureState ψ)) ∧
  Tendsto (fun a => (negativity (reducedAB (psiExp a)) + negativity (reducedAC (psiExp a))) /
    negativity (pureState (psiExp a))) (𝓝[>] 0) (𝓝 (√2))

/-! ### The equality cases -/

/-- `ψ = Ψ_{AB₁} ⊗ Ψ_{B₂C}` for a splitting `H_B ⊇ H_{B₁} ⊗ H_{B₂}` of `B`: up to a local unitary
`U` on `B`, the space of `B` contains `C^m ⊗ C^n` as the span of the basis vectors `e(k, l)` (with
`e` injective), and `ψ(a, b, c) = ∑_{k,l} U_{b, e(k,l)} Ψ₁(a, k) Ψ₂(l, c)` for unit vectors `Ψ₁` on
`A × B₁` and `Ψ₂` on `B₂ × C`. -/
def SplitsB {dA dB dC : ℕ} (ψ : Fin dA × Fin dB × Fin dC → ℂ) : Prop :=
  ∃ (m n : ℕ) (e : Fin m × Fin n → Fin dB), Function.Injective e ∧
    ∃ U ∈ unitaryGroup (Fin dB) ℂ, ∃ (Ψ₁ : Fin dA × Fin m → ℂ) (Ψ₂ : Fin n × Fin dC → ℂ),
      ∑ x, ‖Ψ₁ x‖ ^ 2 = 1 ∧ ∑ x, ‖Ψ₂ x‖ ^ 2 = 1 ∧
      ∀ a b c, ψ (a, b, c) = ∑ k, ∑ l, U b (e (k, l)) * (Ψ₁ (a, k) * Ψ₂ (l, c))

/-- The same with `B` and `C` exchanged: `ψ = Ψ_{AC₁} ⊗ Ψ_{C₂B}` for a splitting
`H_C ⊇ H_{C₁} ⊗ H_{C₂}` of `C`, up to a local unitary `U` on `C`. -/
def SplitsC {dA dB dC : ℕ} (ψ : Fin dA × Fin dB × Fin dC → ℂ) : Prop :=
  ∃ (m n : ℕ) (e : Fin m × Fin n → Fin dC), Function.Injective e ∧
    ∃ U ∈ unitaryGroup (Fin dC) ℂ, ∃ (Ψ₁ : Fin dA × Fin m → ℂ) (Ψ₂ : Fin n × Fin dB → ℂ),
      ∑ x, ‖Ψ₁ x‖ ^ 2 = 1 ∧ ∑ x, ‖Ψ₂ x‖ ^ 2 = 1 ∧
      ∀ a b c, ψ (a, b, c) = ∑ k, ∑ l, U c (e (k, l)) * (Ψ₁ (a, k) * Ψ₂ (l, b))

/-- Lyu, paragraph "Equality" (new in v2): "Equality in Eq. (1) holds exactly when `A` shares all
its negativity with one party: `H_B ⊇ H_{B₁} ⊗ H_{B₂}` and `ψ = Ψ_{AB₁} ⊗ Ψ_{B₂C}`, or the same with
`B` and `C` exchanged." -/
def EqualityCases : Prop :=
  ∀ (dA dB dC : ℕ) (ψ : Fin dA × Fin dB × Fin dC → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 →
    (negativity (reducedAB ψ) ^ 2 + negativity (reducedAC ψ) ^ 2 = negativity (pureState ψ) ^ 2 ↔
      SplitsB ψ ∨ SplitsC ψ)

/-! ### Mixed states -/

section Mixed

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- The reduced state `ρ_AB = Tr_C ρ` of a state `ρ` of `ABC`. -/
def traceOutC (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q => ∑ c, ρ (p.1, p.2, c) (q.1, q.2, c)

/-- The reduced state `ρ_AC = Tr_B ρ` of a state `ρ` of `ABC`. -/
def traceOutB (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (A × C) (A × C) ℂ :=
  Matrix.of fun p q => ∑ b, ρ (p.1, b, p.2) (q.1, b, q.2)

/-- `ρ = ∑_k p_k |ψ_k⟩⟨ψ_k|` is a decomposition of `ρ` into `n` pure states with probabilities
`p_k`. -/
def IsPureDecomposition (ρ : Matrix (A × B × C) (A × B × C) ℂ) {n : ℕ} (p : Fin n → ℝ)
    (ψ : Fin n → A × B × C → ℂ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧ (∀ k, ∑ x, ‖ψ k x‖ ^ 2 = 1) ∧
    ρ = ∑ k, (p k : ℂ) • pureState (ψ k)

variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- The convex-roof extended negativity across `A|BC` (Lee, Chi, Oh and Kim):
`N^cr_{A|BC}(ρ) = inf ∑_k p_k N_A(ψ_k)`, the infimum over all decompositions
`ρ = ∑_k p_k |ψ_k⟩⟨ψ_k|` into finitely many pure states. -/
def crenABC (ρ : Matrix (A × B × C) (A × B × C) ℂ) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (p : Fin n → ℝ) (ψ : Fin n → A × B × C → ℂ),
    IsPureDecomposition ρ p ψ ∧ r = ∑ k, p k * negativity (pureState (ψ k))}

end Mixed

/-- Lyu, "Conclusion", Eq. (4): "Second, the theorem extends to mixed states. [...] the smallest
right side is the convex-roof extended negativity `N^cr_{A|BC}(ρ) = min ∑_k p_k N_A(ψ_k)`. Hence
`N_AB² + N_AC² ≤ N^cr_{A|BC}(ρ)²`." Here `ρ` is any state (positive semidefinite, trace one) of
three parties of finite dimensions, `N_AB = N(Tr_C ρ)` and `N_AC = N(Tr_B ρ)`. -/
def MixedMonogamy : Prop :=
  ∀ (dA dB dC : ℕ) (ρ : Matrix (Fin dA × Fin dB × Fin dC) (Fin dA × Fin dB × Fin dC) ℂ),
    ρ.PosSemidef → ρ.trace = 1 →
    negativity (traceOutC ρ) ^ 2 + negativity (traceOutB ρ) ^ 2 ≤ crenABC ρ ^ 2

/-! ### The residual tangle and the three-tangle -/

section Tangle

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- The negativity residual `π_A = N_A² - N_AB² - N_AC²` of a pure state of `ABC`. -/
def residualA (ψ : A × B × C → ℂ) : ℝ :=
  negativity (pureState ψ) ^ 2 - negativity (reducedAB ψ) ^ 2 - negativity (reducedAC ψ) ^ 2

/-- The same state with the parties listed as `B, A, C`, so that `residualA (focusB ψ)` is the
residual `π_B = N_B² - N_BA² - N_BC²` of `B`. -/
def focusB (ψ : A × B × C → ℂ) : B × A × C → ℂ := fun x => ψ (x.2.1, x.1, x.2.2)

/-- The same state with the parties listed as `C, A, B`, so that `residualA (focusC ψ)` is the
residual `π_C = N_C² - N_CA² - N_CB²` of `C`. -/
def focusC (ψ : A × B × C → ℂ) : C × A × B → ℂ := fun x => ψ (x.2.1, x.2.2, x.1)

/-- The negativity three-tangle of Ou and Fan, `π = (π_A + π_B + π_C) / 3`. -/
def threeTangle (ψ : A × B × C → ℂ) : ℝ :=
  (residualA ψ + residualA (focusB ψ) + residualA (focusC ψ)) / 3

/-- `ψ` is a product across the cut `A|BC`. -/
def IsProductA (ψ : A × B × C → ℂ) : Prop :=
  ∃ (α : A → ℂ) (φ : B × C → ℂ), ∀ a b c, ψ (a, b, c) = α a * φ (b, c)

/-- `ψ` is a product across the cut `B|AC`. -/
def IsProductB (ψ : A × B × C → ℂ) : Prop :=
  ∃ (β : B → ℂ) (φ : A × C → ℂ), ∀ a b c, ψ (a, b, c) = β b * φ (a, c)

/-- `ψ` is a product across the cut `C|AB`. -/
def IsProductC (ψ : A × B × C → ℂ) : Prop :=
  ∃ (γ : C → ℂ) (φ : A × B → ℂ), ∀ a b c, ψ (a, b, c) = γ c * φ (a, b)

end Tangle

/-- Lyu, "Conclusion": "First, the residual `π_A = N_A² - N_AB² - N_AC²` is nonnegative in all
dimensions, and by the equality characterization it vanishes exactly when `ψ = Ψ_{AB₁} ⊗ Ψ_{B₂C}`,
or the same with `B` and `C` exchanged." -/
def ResidualTangle : Prop :=
  ∀ (dA dB dC : ℕ) (ψ : Fin dA × Fin dB × Fin dC → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 →
    0 ≤ residualA ψ ∧ (residualA ψ = 0 ↔ SplitsB ψ ∨ SplitsC ψ)

/-- Lyu, "Conclusion": "So the negativity-based three-tangle of Ou and Fan,
`π = (π_A + π_B + π_C)/3`, is nonnegative in all dimensions [...]. It vanishes exactly when `ψ` is
a product across one of the cuts `A|BC`, `B|AC`, `C|AB`. Thus `π > 0` for every genuinely
tripartite entangled pure state." -/
def ThreeTangle : Prop :=
  ∀ (dA dB dC : ℕ) (ψ : Fin dA × Fin dB × Fin dC → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 →
    0 ≤ threeTangle ψ ∧ (threeTangle ψ = 0 ↔ IsProductA ψ ∨ IsProductB ψ ∨ IsProductC ψ)

/-! ### The area-law remark -/

/-- The Bell pair `(|00⟩ + |11⟩)/√2` of two qubits, as a function of the two qubit values. -/
def bell (x y : Fin 2) : ℂ := if x = y then (((√2)⁻¹ : ℝ) : ℂ) else 0

/-- `A` shares `n` Bell pairs with each of `B` and `C`: `A` holds `2n` qubits `(a₁, a₂)`, `B` holds
`n` qubits `b` and `C` holds `n` qubits `c`, and the state is the product of the Bell pairs
`(a₁ᵢ, bᵢ)` and `(a₂ᵢ, cᵢ)`, `ψ = ∏ᵢ Φ(a₁ᵢ, bᵢ) ∏ᵢ Φ(a₂ᵢ, cᵢ)`. -/
def bellPairs (n : ℕ) :
    ((Fin n → Fin 2) × (Fin n → Fin 2)) × (Fin n → Fin 2) × (Fin n → Fin 2) → ℂ :=
  fun v => (∏ i, bell (v.1.1 i) (v.2.1 i)) * ∏ i, bell (v.1.2 i) (v.2.2 i)

/-- Lyu, "Conclusion": "Interestingly, in the decomposition `N_A² = N_AB² + N_AC² + π_A`, the
multipartite residual outgrows the bipartite terms in area-law states: if `A` shares `n` Bell
pairs with each of `B` and `C`, `π_A/N_A² → 1` as `n` grows, even though the state is a product of
Bell pairs." The state `bellPairs n` is a unit vector for every `n`. -/
def AreaLawResidual : Prop :=
  (∀ n, ∑ x, ‖bellPairs n x‖ ^ 2 = 1) ∧
    Tendsto (fun n => residualA (bellPairs n) / negativity (pureState (bellPairs n)) ^ 2) atTop
      (𝓝 1)

/-! ### Lemma 1 (row dominance) is sharp -/

open scoped Kronecker

section RowMatrix

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]

/-- Lyu's Schmidt form `ψ = ∑_{i<r} s_i |i⟩_A |w_i⟩_BC` with `s_i > 0` and both `{|i⟩_A}`
(here the vectors `u_i`) and `{|w_i⟩_BC}` orthonormal. -/
def IsSchmidtForm {r : ℕ} (ψ : A × B × C → ℂ) (s : Fin r → ℝ) (u : Fin r → A → ℂ)
    (w : Fin r → B × C → ℂ) : Prop :=
  (∀ i, 0 < s i) ∧ (∀ i j, ∑ a, star (u i a) * u j a = if i = j then 1 else 0) ∧
    (∀ i j, ∑ y, star (w i y) * w j y = if i = j then 1 else 0) ∧
    ∀ a b c, ψ (a, b, c) = ∑ i, (s i : ℂ) * u i a * w i (b, c)

/-- The block `P_ij = ⟨i|_A P |j⟩_A` of an operator `P` on `A × X` in the Schmidt basis
`|i⟩_A = u_i` of `A`: an operator on `X`. -/
def schmidtBlock {X : Type*} {r : ℕ} (u : Fin r → A → ℂ) (P : Matrix (A × X) (A × X) ℂ)
    (i j : Fin r) : Matrix X X ℂ :=
  Matrix.of fun x x' => ∑ a, ∑ a', star (u i a) * P (a, x) (a', x') * u j a'

/-- Lyu's `Z_ij = p P_ij ⊗ I + q I ⊗ Q_ij`, an operator on `BC`. -/
def blockZ {r : ℕ} (p q : ℝ) (u : Fin r → A → ℂ) (P : Matrix (A × B) (A × B) ℂ)
    (Q : Matrix (A × C) (A × C) ℂ) (i j : Fin r) : Matrix (B × C) (B × C) ℂ :=
  (p : ℂ) • (schmidtBlock u P i j ⊗ₖ (1 : Matrix C C ℂ)) +
    (q : ℂ) • ((1 : Matrix B B ℂ) ⊗ₖ schmidtBlock u Q i j)

/-- Lyu's matrix `M` (before Lemma 1): `M_ii = ⟨w_i|Z_ii|w_i⟩` (a real number) and
`M_ij = 1/2 + Re⟨w_j|Z_ij|w_i⟩` for `i ≠ j`. -/
def rowMatrix {r : ℕ} (p q : ℝ) (u : Fin r → A → ℂ) (w : Fin r → B × C → ℂ)
    (P : Matrix (A × B) (A × B) ℂ) (Q : Matrix (A × C) (A × C) ℂ) (i j : Fin r) : ℝ :=
  if i = j then (star (w i) ⬝ᵥ (blockZ p q u P Q i i *ᵥ w i)).re
  else 1 / 2 + (star (w j) ⬝ᵥ (blockZ p q u P Q i j *ᵥ w i)).re

end RowMatrix

/-- The three-qubit state `ψ = (|000⟩ + x|101⟩ + y|110⟩)/√2`. -/
def psiRow (x y : ℝ) : Fin 2 × Fin 2 × Fin 2 → ℂ := fun v =>
  if v = (0, 0, 0) then (((√2)⁻¹ : ℝ) : ℂ) else if v = (1, 0, 1) then ((x / √2 : ℝ) : ℂ)
  else if v = (1, 1, 0) then ((y / √2 : ℝ) : ℂ) else 0

/-- The singlet `(|01⟩ - |10⟩)/√2` of two qubits. -/
def singlet : Fin 2 × Fin 2 → ℂ := fun v =>
  if v = (0, 1) then (((√2)⁻¹ : ℝ) : ℂ) else if v = (1, 0) then -(((√2)⁻¹ : ℝ) : ℂ) else 0

/-- The projector `|singlet⟩⟨singlet|` onto the singlet of two qubits. -/
def singletProj : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := vecMulVec singlet (star singlet)

/-- The Schmidt coefficients `s_0 = s_1 = 1/√2` of `psiRow x y`. -/
def sRow : Fin 2 → ℝ := fun _ => (√2)⁻¹

/-- The Schmidt basis `|0⟩, |1⟩` of `A` for `psiRow x y`. -/
def uRow : Fin 2 → Fin 2 → ℂ := fun i a => if i = a then 1 else 0

/-- The Schmidt vectors `w_0 = |00⟩` and `w_1 = x|01⟩ + y|10⟩` of `BC` for `psiRow x y`. -/
def wRow (x y : ℝ) : Fin 2 → Fin 2 × Fin 2 → ℂ := fun i v =>
  if i = 0 then (if v = (0, 0) then 1 else 0)
  else if v = (0, 1) then (x : ℂ) else if v = (1, 0) then (y : ℂ) else 0

/-- Lyu, after Lemma 1: "Lemma 1 is sharp: equality holds for a nonempty `S`. For
`ψ = (|000⟩ + x|101⟩ + y|110⟩)/√2` with `x² + y² = 1`, take `P` and `Q` to be the projectors onto
the singlet `(|01⟩ - |10⟩)/√2` of `AB` and of `AC`, and `(p, q) = (y, x)`. Here `w_0 = |00⟩` and
`w_1 = x|01⟩ + y|10⟩`. Both projectors vanish on `|0⟩_A|w_0⟩`, so `M_00 = 0`, while
`⟨w_1|Z_01|w_0⟩ = -1/2`, so `M_01 = 1/2 - 1/2 = 0`. Hence `M_00 + M_01 = 0` with `S = {1}`."
Lemma 1 takes weights `p, q ≥ 0` with `p² + q² ≤ 1`, so here `x, y ≥ 0`. The statement records
that `ψ` is a unit vector with the stated Schmidt form, that `P = Q` is a projector with
`0 ≤ P ≤ I` vanishing on `|00⟩`, that `(p, q) = (y, x)` is admissible, and the values above. -/
def RowDominanceSharp : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 2 + y ^ 2 = 1 →
    ∑ v, ‖psiRow x y v‖ ^ 2 = 1 ∧ IsSchmidtForm (psiRow x y) sRow uRow (wRow x y) ∧
    singletProj.PosSemidef ∧ (1 - singletProj).PosSemidef ∧
    singletProj * singletProj = singletProj ∧
    singletProj *ᵥ (fun v => if v = (0, 0) then 1 else 0) = 0 ∧
    0 ≤ y ∧ 0 ≤ x ∧ y ^ 2 + x ^ 2 ≤ 1 ∧
    star (wRow x y 1) ⬝ᵥ (blockZ y x uRow singletProj singletProj 0 1 *ᵥ wRow x y 0) = -1 / 2 ∧
    rowMatrix y x uRow (wRow x y) singletProj singletProj 0 0 = 0 ∧
    rowMatrix y x uRow (wRow x y) singletProj singletProj 0 1 = 0 ∧
    rowMatrix y x uRow (wRow x y) singletProj singletProj 0 0 +
      ∑ j ∈ ({1} : Finset (Fin 2)), rowMatrix y x uRow (wRow x y) singletProj singletProj 0 j = 0

/-! ### Lemma 1 (row dominance), the copositivity of `M`, and the witness form -/

/-- Lyu, Lemma 1 (row dominance): "For every row `i` and every set `S` of indices other than `i`,
`M_ii + ∑_{j ∈ S} M_ij ≥ 0`." The setting is the paper's: `ψ = ∑_{i<r} s_i |i⟩_A |w_i⟩_BC` in
Schmidt form, `0 ≤ P ≤ I` on `AB` and `0 ≤ Q ≤ I` on `AC` (Hermitian, all eigenvalues in
`[0, 1]`), `p, q ≥ 0` with `p² + q² ≤ 1`, and `M` built from the blocks of `P` and `Q` in the
Schmidt basis of `A` (`rowMatrix`). -/
def RowDominance : Prop :=
  ∀ (dA dB dC r : ℕ) (ψ : Fin dA × Fin dB × Fin dC → ℂ) (s : Fin r → ℝ) (u : Fin r → Fin dA → ℂ)
    (w : Fin r → Fin dB × Fin dC → ℂ), IsSchmidtForm ψ s u w →
    ∀ (P : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (Q : Matrix (Fin dA × Fin dC) (Fin dA × Fin dC) ℂ),
      P.PosSemidef → (1 - P).PosSemidef → Q.PosSemidef → (1 - Q).PosSemidef →
      ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p ^ 2 + q ^ 2 ≤ 1 →
        ∀ (i : Fin r) (S : Finset (Fin r)), i ∉ S →
          0 ≤ rowMatrix p q u w P Q i i + ∑ j ∈ S, rowMatrix p q u w P Q i j

/-- Lyu, "Witness form" and proof of Theorem 1: `M` is "the real symmetric `r × r` matrix" with
"`M_ii ≥ 0` because `Z_ii ≥ 0`", and "row dominance implies copositivity in one line": "So `M` is
copositive", that is, "`tᵀ M t ≥ 0` for every vector `t` with nonnegative entries". The setting is
that of Lemma 1 (`RowDominance`). -/
def RowMatrixCopositive : Prop :=
  ∀ (dA dB dC r : ℕ) (ψ : Fin dA × Fin dB × Fin dC → ℂ) (s : Fin r → ℝ) (u : Fin r → Fin dA → ℂ)
    (w : Fin r → Fin dB × Fin dC → ℂ), IsSchmidtForm ψ s u w →
    ∀ (P : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (Q : Matrix (Fin dA × Fin dC) (Fin dA × Fin dC) ℂ),
      P.PosSemidef → (1 - P).PosSemidef → Q.PosSemidef → (1 - Q).PosSemidef →
      ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p ^ 2 + q ^ 2 ≤ 1 →
        (∀ i j, rowMatrix p q u w P Q i j = rowMatrix p q u w P Q j i) ∧
        (∀ i, 0 ≤ rowMatrix p q u w P Q i i) ∧
        ∀ t : Fin r → ℝ, (∀ i, 0 ≤ t i) →
          0 ≤ ∑ i, ∑ j, t i * rowMatrix p q u w P Q i j * t j

/-- Lyu, "Equality": "Using `pq ≤ κp, κq` in step (c) sharpens the proof of Theorem 1 to
`sᵀ M s ≥ (1 - κ) ∑_i s_i² M_ii`", where `κ = max(p, q)`. Stated for every `t ≥ 0` in place of the
Schmidt coefficients `s` (the proof is the same), in the setting of Lemma 1 (`RowDominance`). -/
def SharpenedCopositivity : Prop :=
  ∀ (dA dB dC r : ℕ) (ψ : Fin dA × Fin dB × Fin dC → ℂ) (s : Fin r → ℝ) (u : Fin r → Fin dA → ℂ)
    (w : Fin r → Fin dB × Fin dC → ℂ), IsSchmidtForm ψ s u w →
    ∀ (P : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (Q : Matrix (Fin dA × Fin dC) (Fin dA × Fin dC) ℂ),
      P.PosSemidef → (1 - P).PosSemidef → Q.PosSemidef → (1 - Q).PosSemidef →
      ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p ^ 2 + q ^ 2 ≤ 1 →
        ∀ t : Fin r → ℝ, (∀ i, 0 ≤ t i) →
          (1 - max p q) * ∑ i, t i ^ 2 * rowMatrix p q u w P Q i i ≤
            ∑ i, ∑ j, t i * rowMatrix p q u w P Q i j * t j

/-- Lyu's witness `W = p P ⊗ I_C + q Q ⊗ I_B` on `ABC`, for `P` on `AB` and `Q` on `AC`. -/
def witnessOp {A B C : Type*} [DecidableEq B] [DecidableEq C] (p q : ℝ)
    (P : Matrix (A × B) (A × B) ℂ) (Q : Matrix (A × C) (A × C) ℂ) :
    Matrix (A × B × C) (A × B × C) ℂ :=
  Matrix.of fun x y => (p : ℂ) * P (x.1, x.2.1) (y.1, y.2.1) * (if x.2.2 = y.2.2 then 1 else 0) +
    (q : ℂ) * Q (x.1, x.2.2) (y.1, y.2.2) * (if x.2.1 = y.2.1 then 1 else 0)

/-- Lyu, "Witness form", Eq. (2): "Writing Eq. (1) as `N_A ≥ (N_AB² + N_AC²)^{1/2}`, it therefore
holds if and only if `N_A + Tr Wψ^{T_A} ≥ 0` for every `W = p P ⊗ I_C + q Q ⊗ I_B`, with
`0 ≤ P ≤ I` on `AB`, `0 ≤ Q ≤ I` on `AC`, `p, q ≥ 0`, `p² + q² ≤ 1`, and `ψ^{T_A}` the partial
transpose of `|ψ⟩⟨ψ|`." For every pure state, Eq. (1) is equivalent to Eq. (2). (`Tr Wψ^{T_A}` is
real, as `W` and `ψ^{T_A}` are Hermitian; it is written as a real part.) -/
def WitnessForm : Prop :=
  ∀ (dA dB dC : ℕ) (ψ : Fin dA × Fin dB × Fin dC → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 →
    (negativity (reducedAB ψ) ^ 2 + negativity (reducedAC ψ) ^ 2 ≤ negativity (pureState ψ) ^ 2 ↔
      ∀ (P : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
        (Q : Matrix (Fin dA × Fin dC) (Fin dA × Fin dC) ℂ),
        P.PosSemidef → (1 - P).PosSemidef → Q.PosSemidef → (1 - Q).PosSemidef →
        ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p ^ 2 + q ^ 2 ≤ 1 →
          0 ≤ negativity (pureState ψ) +
            (witnessOp p q P Q * partialTranspose (pureState ψ)).trace.re)

/-- Lyu, "Witness form", Eq. (3): with the blocks of `P`, `Q` in the Schmidt basis,
"`sᵀ M s = N_A + Tr Wψ^{T_A}`", for `W = p P ⊗ I_C + q Q ⊗ I_B` and a normalized `ψ` in Schmidt
form. The paper takes the partial transpose in the Schmidt basis `{|i⟩_A}`; the package's
`partialTranspose` is taken in the computational basis, so here `M` is built from the blocks in the
complex-conjugate basis `ū_i`, which is the Schmidt basis itself when the `u_i` are real, as for
the paper's `|i⟩_A`. The identity holds for all `P`, `Q`, `p`, `q`. -/
def SchmidtWitnessIdentity : Prop :=
  ∀ (dA dB dC r : ℕ) (ψ : Fin dA × Fin dB × Fin dC → ℂ) (s : Fin r → ℝ) (u : Fin r → Fin dA → ℂ)
    (w : Fin r → Fin dB × Fin dC → ℂ), IsSchmidtForm ψ s u w → ∑ x, ‖ψ x‖ ^ 2 = 1 →
    ∀ (P : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (Q : Matrix (Fin dA × Fin dC) (Fin dA × Fin dC) ℂ) (p q : ℝ),
      ∑ i, ∑ j, s i * rowMatrix p q (fun i a => star (u i a)) w P Q i j * s j =
        negativity (pureState ψ) + (witnessOp p q P Q * partialTranspose (pureState ψ)).trace.re

/-- Lyu, "Equality": "It remains to show that Eq. (1) is strict when `N_AB, N_AC > 0`." -/
def StrictMonogamy : Prop :=
  ∀ (dA dB dC : ℕ) (ψ : Fin dA × Fin dB × Fin dC → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 →
    0 < negativity (reducedAB ψ) → 0 < negativity (reducedAC ψ) →
      negativity (reducedAB ψ) ^ 2 + negativity (reducedAC ψ) ^ 2 < negativity (pureState ψ) ^ 2

/-- **OQM E32, monogamy of the squared negativity.** Every normalized pure state of three parties
of arbitrary finite dimensions satisfies `N(A|B)² + N(A|C)² ≤ N(A|BC)²`. The `sorry` marks the
statement to be proved; the proof is `E32.negativityMonogamy` in `E32/Main.lean`, which
`Solution.lean` imports. -/
theorem negativityMonogamy : NegativityMonogamy := by
  sorry

/-! ### The theorems of version 2

Each `sorry` below marks a statement to be proved; the proofs are the theorems of the same names in
`E32/MainMore.lean`, which `Solution.lean` imports. -/

namespace MainMore

/-- Sharpness of the constant: `Φ ⊗ |0⟩_C` attains equality, with `N_A > 0` for entangled `Φ`. -/
theorem constantEquality : ConstantEquality := by
  sorry

/-- The maximally entangled `Φ_d ⊗ |0⟩_C` has `N_AC = 0` and `N_AB = N_A = (d - 1)/2`: an extra
instance of `ConstantEquality`, not a claim of the paper. -/
theorem maxEntangledEquality : MaxEntangledEquality := by
  sorry

/-- The constant `1` of Theorem 1 cannot be lowered. -/
theorem constantSharp : ConstantSharp := by
  sorry

/-- The family `ψ_a`: `N_AB = N_AC` and `N_AB/N_A → 1/√2` as `a → 0⁺`. -/
theorem exponentFamily : ExponentFamily := by
  sorry

/-- `N_AB^α + N_AC^α ≤ N_A^α` fails for every `α < 2`. -/
theorem exponentSharp : ExponentSharp := by
  sorry

/-- `N_AB^α + N_AC^α ≤ N_A^α` holds for every `α ≥ 2`. -/
theorem exponentAboveTwo : ExponentAboveTwo := by
  sorry

/-- The best linear relation `N_AB + N_AC ≤ √2 N_A`, with `√2` attained in the limit. -/
theorem linearRelation : LinearRelation := by
  sorry

/-- Equality holds exactly for `Ψ_{AB₁} ⊗ Ψ_{B₂C}` or `Ψ_{AC₁} ⊗ Ψ_{C₂B}`. -/
theorem equalityCases : EqualityCases := by
  sorry

/-- Mixed states: `N_AB² + N_AC² ≤ N^cr_{A|BC}(ρ)²`. -/
theorem mixedMonogamy : MixedMonogamy := by
  sorry

/-- The residual `π_A` is nonnegative and vanishes exactly in the equality cases. -/
theorem residualTangle : ResidualTangle := by
  sorry

/-- The three-tangle is nonnegative and vanishes exactly on products across one cut. -/
theorem threeTangle : ThreeTangle := by
  sorry

/-- Area-law states: with `n` Bell pairs between `A` and each of `B`, `C`, `π_A/N_A² → 1`. -/
theorem areaLawResidual : AreaLawResidual := by
  sorry

/-- Lemma 1 (row dominance) is sharp: Lyu's example gives `M_00 + M_01 = 0`. -/
theorem rowDominanceSharp : RowDominanceSharp := by
  sorry

/-- Lemma 1 (row dominance): `M_ii + ∑_{j ∈ S} M_ij ≥ 0` for every row `i` and every `S ∌ i`. -/
theorem rowDominance : RowDominance := by
  sorry

/-- `M` is symmetric, with `M_ii ≥ 0`, and copositive: `tᵀ M t ≥ 0` for every `t ≥ 0`. -/
theorem rowMatrixCopositive : RowMatrixCopositive := by
  sorry

/-- The sharpened bound of "Equality": `tᵀ M t ≥ (1 - max(p, q)) ∑_i t_i² M_ii` for `t ≥ 0`. -/
theorem sharpenedCopositivity : SharpenedCopositivity := by
  sorry

/-- The witness form, Eq. (2): for every pure state, Eq. (1) holds iff `N_A + Tr Wψ^{T_A} ≥ 0` for
every admissible witness `W`. -/
theorem witnessForm : WitnessForm := by
  sorry

/-- Eq. (3): `sᵀ M s = N_A + Tr Wψ^{T_A}` for a normalized Schmidt form, with `M` built in the
complex-conjugate Schmidt basis (see `SchmidtWitnessIdentity`). -/
theorem schmidtWitnessIdentity : SchmidtWitnessIdentity := by
  sorry

/-- Eq. (1) is strict when `N_AB, N_AC > 0`. -/
theorem strictMonogamy : StrictMonogamy := by
  sorry

end MainMore

end E32
