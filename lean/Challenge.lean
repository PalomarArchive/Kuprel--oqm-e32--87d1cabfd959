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
(arXiv:2611.40361v2), whose Theorem 1 is this inequality; the paper's other claims (the equality
cases, sharpness, the corollaries and the mixed-state extension) are not formalized.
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

/-- **OQM E32, monogamy of the squared negativity.** Every normalized pure state of three parties
of arbitrary finite dimensions satisfies `N(A|B)² + N(A|C)² ≤ N(A|BC)²`. The `sorry` marks the
statement to be proved; the proof is `E32.negativityMonogamy` in `E32/Main.lean`, which
`Solution.lean` imports. -/
theorem negativityMonogamy : NegativityMonogamy := by
  sorry

end E32
