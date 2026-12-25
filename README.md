# E32 · Monogamy of the squared negativity for three parties, proved in Lean

**Status: proved in Lean 4.37.1 with Mathlib v4.37.1, with Lean's module system.** Six modules,
about 1,600 lines in all, prove that every pure state of three parties of arbitrary finite
dimensions satisfies N(A|B)² + N(A|C)² ≤ N(A|BC)², where N is the negativity. There is no added
axiom, no `native_decide` and no `sorry` outside the statement file
[Challenge.lean](lean/Challenge.lean), and the theorem `E32.negativityMonogamy` depends only on
`propext`, `Classical.choice` and `Quot.sound` ([output/axioms.txt](output/axioms.txt)). The theorem
is not new: it is Theorem 1 of Liuke Lyu's preprint "Quantum Negativity Is Monogamous"
(arXiv:2611.40361v2, 2026), the claimed proof of a conjecture of He and Vidal. This repository adds
a machine-checked proof of it, which follows Lyu's argument with some steps done differently. No
earlier formalization is known: Lyu's preprint contains no Lean code, the catalogue entry's Lean
field read "Not formalized" when this work was done, and on 24 December 2026 neither the Palomar
registry nor google-deepmind/formal-conjectures had an entry on the monogamy of the negativity. No
wider search was made. The Lean statement, the proofs and these documents were written by
Anthropic's Claude, running as Claude Code agents directed by Brett Kuprel, and were reviewed only
by other Claude agents (see [AI use](#ai-use) and [Review](#review)).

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
("Disentangling theorem and monogamy for entanglement negativity", arXiv:1401.5843, Phys. Rev. A
91, 012339 (2015)) found no violation in numerical searches over random pure states of
m ⊗ m ⊗ m systems for m = 2, 3, 4, and conjectured it for pure states of arbitrary three-party
systems. This account of their paper follows the catalogue entry, whose reviewers read it in full;
it was not read for this formalization. According to Lyu, the same inequality, with the
negativities normalized by d − 1, had appeared earlier for qudits in a paper of Kim, Joo and Lee
(2011), and before his preprint it was known only in special cases: 2 ⊗ 2 ⊗ 2ⁿ (Luo and Li, Ann.
Phys. 362, 511 (2015)), 2 ⊗ 2 ⊗ 3 (Gao, Yan and Gao, Results Phys. 31, 104983 (2021)) and, after
Audenaert reformulated it as a block-matrix inequality, a qubit A with d_B = d_C (Audenaert, Linear
Multilinear Algebra 63, 2526 (2015)). These three papers were not read for this formalization.
The catalogue entry also reports that He and Vidal tested numerically, for four qubits, the
generalization N(A|B₁⋯Bₙ)² ≥ Σᵢ N(A|Bᵢ)² to more parties; Lyu notes that his argument does not
extend to it directly, and it is not addressed here. Lyu claimed a proof in all finite
dimensions as Theorem 1 of arXiv:2611.40361 (version 1 of 30 November 2026, version 2 of 4
December 2026), a preprint that has not been peer reviewed. The catalogue lists the entry as
claimed solved.

## The result

```lean
theorem E32.negativityMonogamy : E32.NegativityMonogamy

def NegativityMonogamy : Prop :=
  ∀ (dA dB dC : ℕ) (ψ : Fin dA × Fin dB × Fin dC → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 →
    negativity (reducedAB ψ) ^ 2 + negativity (reducedAC ψ) ^ 2 ≤ negativity (pureState ψ) ^ 2
```

The definitions and the statement are in [lean/E32/Defs.lean](lean/E32/Defs.lean).
[lean/Challenge.lean](lean/Challenge.lean) repeats them byte for byte and states the theorem with
`sorry`; [lean/E32/Main.lean](lean/E32/Main.lean) proves it, and
[lean/Solution.lean](lean/Solution.lean) imports Main. The definitions, with their implicit and
instance arguments left out:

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

These points come from the review of the statement and from the audit (see [Review](#review)).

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
  this is standard but not formalized.
* **Scope.** Theorem 1 of the paper, the inequality, is formalized in full. The paper's other
  claims are not: the characterization of the equality cases (new in version 2), the sharpness of
  the constant and of the exponent 2, the corollaries on the residual tangle and on the negativity
  three-tangle, and the extension to mixed states with the convex-roof extended negativity.
* **The bound is attained.** For the Bell pair (|00⟩ + |11⟩)/√2 on AB times |0⟩ on C,
  ρ_AB^{T_A} is half the swap operator, with eigenvalues 1/2, 1/2, 1/2 and −1/2, so
  N(A|B) = 1/2; ρ_AC is the product (1/2)·1 ⊗ |0⟩⟨0|, whose partial transpose is itself, so
  N(A|C) = 0; and the two Schmidt coefficients across A|BC are 1/√2, so N(A|BC) = 1/2. So the
  hypothesis can be met, equality occurs, and the version with a strict inequality is false. The
  review of the statement also proved these values in Lean, in a scratch file that is not part of
  this repository.
* **Linter options.** [TraceNorm.lean](lean/E32/TraceNorm.lean) switches off two linters:
  `linter.unusedSectionVars` for the whole file and `linter.unusedVariables` for `neg_le_effect`.
  The statements of that file were fixed before the proofs, and some carry instance arguments, or a
  hypothesis, that their proofs do not use. No statement changes meaning.

## How the proof goes

Write F_i = ψ(i, ·, ·) for the rows of ψ, viewed as d_B × d_C matrices, and s_i for their norms.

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
  here with the explicit contraction of step 2.
* Lyu writes each negativity as a maximum over effects, and the square root as a maximum over unit
  vectors. Only the attained halves are used here: the effects of step 3 and the explicit weights
  of step 5. The other half for effects is proved (`neg_le_effect`) but not used.
* Lyu proves row dominance (his Lemma 1): M_ii + Σ_{j∈S} M_ij ≥ 0 for every set S of indices
  other than i. The proof uses the bound M_ij ≥ −b_j, and he deduces that M is copositive using
  the sets of negative entries. Here the proof works with the rows F_i = s_i w_i, not with M. It
  uses the Cauchy-Schwarz bound in row i and in row j together (`pair_bound`), bounding each
  off-diagonal term below by −(β_ij + β_ji)/2 (step 4). Here β_ij is Lyu's b_j for row i,
  multiplied by s_i². The sum of these bounds is controlled by the diagonal terms, as in his
  Lemma 1. The matrix M is never defined and the lemma for every set S is not stated. But
  `core_inequality` holds for every family of rows F_i with norms s_i, and taking F_i = t_i w_i,
  with Lyu's unit vectors w_i and any t_i ≥ 0, gives tᵀ M t ≥ 0: it contains the copositivity of
  M.

## Files

| Module | Content |
|---|---|
| [Defs](lean/E32/Defs.lean) | the definitions and the statement `NegativityMonogamy` |
| [TraceNormAux](lean/E32/TraceNormAux.lean) | singular value decomposition, spectral theorem in matrix form |
| [TraceNorm](lean/E32/TraceNorm.lean) | contractions, duality, invariance, Hermitian matrices, `exists_effect` |
| [Blocks](lean/E32/Blocks.lean) | Hilbert-Schmidt inner product, block bounds for effects, `core_inequality` |
| [Schmidt](lean/E32/Schmidt.lean) | local unitaries, orthogonal rows, `sq_sum_weight_le_traceNorm` |
| [Main](lean/E32/Main.lean) | trace formulas, `weighted_le`, `negativityMonogamy`, the eigenvalue check |
| [Challenge](lean/Challenge.lean) | the definitions of Defs and the theorem, with `sorry` |
| [Solution](lean/Solution.lean) | imports Main, which proves the theorem |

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
[lean/comparator.json](lean/comparator.json), checks that the theorem `E32.negativityMonogamy` of
Challenge.lean, which imports only Mathlib, is proved in Solution.lean with the same statement and
the same definitions, using no axioms other than `propext`, `Quot.sound` and `Classical.choice`. It
needs Linux and bubblewrap (`bwrap`). Palomar's verification runs the same check and also replays
the proof in the independent kernel con-ron.

**Without Lake.** [lean/build.sh](lean/build.sh) builds the package with plain `lean` against a
prebuilt Mathlib v4.37.1. It compiles every module in dependency order with warnings counted as
errors (Challenge.lean may print only the warning for its deliberate `sorry`); it prints the axioms
of `E32.negativityMonogamy`, of the check lemma `negativity_eq_sum_neg_eigenvalues` and of eight
main steps of the proof, and fails unless they are among `propext`, `Classical.choice` and
`Quot.sound`; and it replays every module in Lean's kernel with `leanchecker`. Set `LEAN` to a
Lean 4.37.1 binary and `PKG` to a directory of built Lake packages; the defaults are paths on the
author's build machine.

**Palomar preflight.** `gh workflow run palomar-preflight.yml -f commit=<sha> -f request_id=<id>`,
with a full 40-character commit and an id of 12 lowercase letters and digits, runs Palomar's
mechanical verification (PalomarSubmission at commit `063828e4`) on this repository. A preflight is
advisory and is not a submission.

**What has been run.**

* On the Lean 4.33.0 version, before the port: a separate audit agent rebuilt the package from a
  clean copy with warnings as errors, found that `E32.negativityMonogamy` depends only on
  `propext`, `Classical.choice` and `Quot.sound`, and replayed every module with `leanchecker`.
* On this Lean 4.37.1 version, on 24 December 2026: every module was compiled in dependency order
  with warnings as errors (Challenge.lean printed only the warning for its `sorry`), and the axioms
  were printed. The record is [output/axioms.txt](output/axioms.txt); it predates the rewording of
  some comments and docstrings, so its line number for the `sorry` is one less than in the current
  Challenge.lean. It was made with the compile tools of the proof campaign, which call the same
  `lean` binary with the same options as build.sh; the leanchecker replay of build.sh and
  `lake comparator` were not part of that run. A further check found that the E32 declarations
  reachable from the statement have identical hashes in the environments of Challenge and of
  Solution, a local stand-in for Comparator.
* On this Lean 4.37.1 version, later on 24 December 2026 (Pacific time), a clean-room check: a
  local script copied the eight .lean files of `lean/` into a new empty directory, scanned them
  for forbidden constructs (none was found), compiled every module with warnings as errors
  (Challenge.lean was allowed only the warning for its `sorry`), printed the axioms of
  `E32.negativityMonogamy` through Solution (`propext`, `Classical.choice` and `Quot.sound`), and
  replayed all eight modules (E32.Defs, E32.TraceNormAux, E32.TraceNorm, E32.Blocks, E32.Schmidt,
  E32.Main, Challenge and Solution) in Lean's kernel with leanchecker 4.37.1. Everything passed.
  The report is [output/replay.txt](output/replay.txt); the files it checked are those of this
  repository.
* `lake comparator` has not been run locally; Palomar's verification runs it.

## Review

All reviewers were AI agents, run separately from the agents that wrote the proofs. No human
expert has reviewed the statement or the proofs. By Lyu's account his proof was found with Claude
Opus 5.5 and Gemini, so the Claude agents that reviewed the statement here are not independent of
a system that helped produce the argument. The kernel check of the proof does not depend on them;
the reading of the statement does. The checks below are in scratch files that are not part of
this repository, except the axiom report and the replay report in [output/](output).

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

## The port to Lean 4.37.1

The proof was first written and audited for Lean 4.33.0 and Mathlib v4.33.0, then ported to Lean
4.37.1, Mathlib v4.37.1 and the module system (Palomar requires Lean v4.35.0-rc2 or later and the
module system). The port changed no definition and no statement. Apart from the module-system header
lines and some docstrings, Defs.lean is unchanged, and a script generated Challenge.lean from it.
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
Phys. Rev. A 75, 062308 (2007)). The negativity is that of Vidal and Werner ("Computable measure of
entanglement", Phys. Rev. A 65, 032314 (2002)). Lyu's paper states that its theorem and proof were
developed in collaboration with Claude Opus 5.5 (Anthropic) and Gemini (Google).

The trace-norm library ([TraceNormAux.lean](lean/E32/TraceNormAux.lean),
[TraceNorm.lean](lean/E32/TraceNorm.lean)) was written for this campaign of formalizations of Open
Quantum Problems entries and is shared with the formalization of entry E36
([Kuprel/oqm-e36](https://github.com/Kuprel/oqm-e36), a different result, prepared for a
separate Palomar submission); the two copies of these files have the same statements and proofs, in the namespaces
E32 and E36. Some of its lemmas, such as `traceNorm_kronecker`, `exists_schmidt`,
`traceNorm_vecMulVec` and `neg_le_effect`, are not used in the proof of E32. The diagonalization
step of `exists_rot_orthogonal` adapts the theorem `schmidt` of
[lean/math/Purifier.lean](https://github.com/Kuprel/quantum/blob/308d3b7d97d42898c6716e79e3217bc2d33fdb50/lean/math/Purifier.lean)
in Brett Kuprel's own Lean library [Kuprel/quantum](https://github.com/Kuprel/quantum), as a
comment in [Schmidt.lean](lean/E32/Schmidt.lean) says; nothing else is taken from that library,
which contains no statement or proof of the negativity inequality. The layout follows the
[Palomar template](https://github.com/PalomarRegistry/PalomarTemplate).

## AI use

Brett Kuprel directed the work. Anthropic's Claude, running as Claude Code
agents (the models claude-opus-5-6 and claude-opus-5-5), wrote the Lean statement, the proofs, the
port to Lean 4.37.1 and the documents of this repository, including this README and
formalization.yaml. The review of the statement and the audit were done by separate Claude agents.
No human expert has reviewed the statement, the proofs or the documents.

## License

[Apache License 2.0](LICENSE). The cited papers keep their own licences.
