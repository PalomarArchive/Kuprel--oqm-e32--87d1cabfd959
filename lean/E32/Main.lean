module

public import E32.Blocks
public import E32.Schmidt

/-!
# OQM E32: the squared negativity is monogamous

We prove `negativityMonogamy`: every normalized pure state `ψ` of three parties satisfies
`N(A|B)² + N(A|C)² ≤ N(A|BC)²`. Huan He and Guifré Vidal conjectured this inequality
(arXiv:1401.5843, Phys. Rev. A 91, 012339 (2015)). The claimed proof is due to Liuke Lyu
(arXiv:2611.40361v2), whose Theorem 1 is this inequality. The paper's other claims (the equality
cases, sharpness, the corollaries and the mixed-state extension) are not formalized.

The proof follows Lyu.
1. A unitary on `A` changes none of the three negativities, and a suitable one makes the rows
   `F_i = ψ(i, ·, ·)` orthogonal (`E32.Schmidt`). Then `(∑ s_i)² ≤ ‖ψ^{T_A}‖₁` for the row norms
   `s_i`, so `N(A|BC) ≥ ((∑ s_i)² - ∑ s_i²) / 2` as `∑ s_i² = 1`.
2. The negativities of the reduced states are attained by effects: `N(A|B) = -Re Tr(P ρ_AB^{T_A})`
   and `N(A|C) = -Re Tr(Q ρ_AC^{T_A})` with `0 ≤ P, Q ≤ 1` (`exists_effect`). In terms of the rows
   these traces are the block sums `∑_{i,j} Re⟨F_j, P_ij F_i⟩` and `∑_{i,j} Re⟨F_j, F_i Q_ijᵀ⟩`.
3. Lyu's row dominance argument (`core_inequality` in `E32.Blocks`) gives
   `p N(A|B) + q N(A|C) ≤ N(A|BC)` for all `p, q ≥ 0` with `p² + q² ≤ 1`, and the choice
   `(p, q) = (N(A|B), N(A|C)) / √(N(A|B)² + N(A|C)²)` gives the claim.

We also check that the negativity of a Hermitian matrix of trace one is the sum of the absolute
values of the negative eigenvalues of its partial transpose (`negativity_eq_sum_neg_eigenvalues`).
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E32

section Normalized

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The negativity of a matrix of trace one is nonnegative, as `‖ρ^{T_X}‖₁ ≥ |Tr ρ^{T_X}| = 1`. -/
theorem negativity_nonneg {ρ : Matrix (X × Y) (X × Y) ℂ} (htr : ρ.trace = 1) :
    0 ≤ negativity ρ := by
  have h := norm_trace_mul_le (isContraction_of_mem_unitaryGroup
    (one_mem (unitaryGroup (X × Y) ℂ))) (partialTranspose ρ)
  rw [Matrix.one_mul, trace_partialTranspose, htr, norm_one] at h
  unfold negativity
  linarith

/-- For a Hermitian matrix of trace one the negativity is the sum of the absolute values of the
negative eigenvalues of the partial transpose. -/
theorem negativity_eq_sum_neg_eigenvalues {ρ : Matrix (X × Y) (X × Y) ℂ} (hρ : ρ.IsHermitian)
    (htr : ρ.trace = 1) :
    negativity ρ = ∑ i, max (-(isHermitian_partialTranspose hρ).eigenvalues i) 0 := by
  have h3 : ∑ i, (isHermitian_partialTranspose hρ).eigenvalues i = 1 := by
    have h4 := congrArg Complex.re (isHermitian_partialTranspose hρ).trace_eq_sum_eigenvalues
    rw [trace_partialTranspose, htr, Complex.one_re, Complex.re_sum] at h4
    rw [h4]
    exact Finset.sum_congr rfl fun i _ => (Complex.ofReal_re _).symm
  rw [negativity, traceNorm_hermitian (isHermitian_partialTranspose hρ), ← h3,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total 0 ((isHermitian_partialTranspose hρ).eigenvalues i) with h | h
  · rw [abs_of_nonneg h, max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonpos h, max_eq_left (by linarith)]
    ring

end Normalized

section States

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

omit [Fintype A] [Fintype B] [Fintype C] in
/-- `|ψ⟩⟨ψ|` is Hermitian. -/
theorem isHermitian_pureState (ψ : A × B × C → ℂ) : (pureState ψ).IsHermitian := by
  ext p q
  simp [pureState, conjTranspose_apply, mul_comm]

omit [Fintype A] [Fintype B] in
/-- `ρ_AB` is Hermitian. -/
theorem isHermitian_reducedAB (ψ : A × B × C → ℂ) : (reducedAB ψ).IsHermitian := by
  ext p q
  simp [reducedAB, pureState, conjTranspose_apply, mul_comm]

omit [Fintype A] [Fintype C] in
/-- `ρ_AC` is Hermitian. -/
theorem isHermitian_reducedAC (ψ : A × B × C → ℂ) : (reducedAC ψ).IsHermitian := by
  ext p q
  simp [reducedAC, pureState, conjTranspose_apply, mul_comm]

/-- `Tr ρ_AB = Tr |ψ⟩⟨ψ|`. -/
theorem trace_reducedAB (ψ : A × B × C → ℂ) : (reducedAB ψ).trace = (pureState ψ).trace := by
  simp [Matrix.trace, reducedAB, Fintype.sum_prod_type]

/-- `Tr ρ_AC = Tr |ψ⟩⟨ψ|`. -/
theorem trace_reducedAC (ψ : A × B × C → ℂ) : (reducedAC ψ).trace = (pureState ψ).trace := by
  simp only [Matrix.trace, reducedAC, Fintype.sum_prod_type, diag_apply, of_apply]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The rows `F_i = ψ(i, ·, ·)` of a vector on `A × B × C`, as matrices on `B × C`. -/
def rows (ψ : A × B × C → ℂ) (i : A) : Matrix B C ℂ := of fun b c => ψ (i, b, c)

omit [Fintype A] in
/-- The Hilbert-Schmidt norm of a row is its norm as a vector on `B × C`. -/
theorem ip_rows (ψ : A × B × C → ℂ) (i : A) : ip (rows ψ i) (rows ψ i) = weight ψ i ^ 2 := by
  rw [ip_self_eq_sum, weight_sq, Fintype.sum_prod_type]
  rfl

/-- `Tr(P ρ_AB^{T_A}) = ∑_{i,j} ⟨F_j, P_ij F_i⟩`. -/
theorem trace_mul_partialTranspose_reducedAB (ψ : A × B × C → ℂ)
    (P : Matrix (A × B) (A × B) ℂ) :
    (P * partialTranspose (reducedAB ψ)).trace =
      ∑ i, ∑ j, ((rows ψ j)ᴴ * (blk P i j * rows ψ i)).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, partialTranspose,
    reducedAB, pureState, rows, blk, conjTranspose_apply, submatrix_apply, of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b' _ => by ring

/-- `Tr(Q ρ_AC^{T_A}) = ∑_{i,j} ⟨F_j, F_i Q_ijᵀ⟩`. -/
theorem trace_mul_partialTranspose_reducedAC (ψ : A × B × C → ℂ)
    (Q : Matrix (A × C) (A × C) ℂ) :
    (Q * partialTranspose (reducedAC ψ)).trace =
      ∑ i, ∑ j, ((rows ψ j)ᴴ * (rows ψ i * (blk Q i j)ᵀ)).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, partialTranspose,
    reducedAC, pureState, rows, blk, conjTranspose_apply, transpose_apply, submatrix_apply,
    of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c' _ => by ring

end States

section Monogamy

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- **The linear form.** For a normalized state with orthogonal rows and weights `p, q ≥ 0` with
`p² + q² ≤ 1`: `p N(A|B) + q N(A|C) ≤ N(A|BC)`. -/
theorem weighted_le (ψ : A × B × C → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (horth : ∀ k l, k ≠ l → ∑ y, ψ (k, y) * star (ψ (l, y)) = 0)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ^ 2 + q ^ 2 ≤ 1) :
    p * negativity (reducedAB ψ) + q * negativity (reducedAC ψ) ≤ negativity (pureState ψ) := by
  obtain ⟨P, hP, hP1, hPtr⟩ :=
    exists_effect (isHermitian_partialTranspose (isHermitian_reducedAB ψ))
  obtain ⟨Q, hQ, hQ1, hQtr⟩ :=
    exists_effect (isHermitian_partialTranspose (isHermitian_reducedAC ψ))
  have hcore := core_inequality hP hP1 hQ hQ1 hp hq hpq (rows ψ) (weight ψ) (weight_nonneg ψ)
    (ip_rows ψ)
  have hAB : ∑ i, ∑ j, ip (rows ψ j) (blk P i j * rows ψ i) =
      (P * partialTranspose (reducedAB ψ)).trace.re := by
    rw [trace_mul_partialTranspose_reducedAB, Complex.re_sum]
    simp only [Complex.re_sum, ip]
  have hAC : ∑ i, ∑ j, ip (rows ψ j) (rows ψ i * (blk Q i j)ᵀ) =
      (Q * partialTranspose (reducedAC ψ)).trace.re := by
    rw [trace_mul_partialTranspose_reducedAC, Complex.re_sum]
    simp only [Complex.re_sum, ip]
  have hpure : (pureState ψ).trace = 1 := by rw [trace_pureState, hψ, Complex.ofReal_one]
  have htrAB : (partialTranspose (reducedAB ψ)).trace.re = 1 := by
    rw [trace_partialTranspose, trace_reducedAB, hpure, Complex.one_re]
  have htrAC : (partialTranspose (reducedAC ψ)).trace.re = 1 := by
    rw [trace_partialTranspose, trace_reducedAC, hpure, Complex.one_re]
  have hsum : ∑ i, weight ψ i ^ 2 = 1 := by
    simp only [weight_sq]
    rw [← hψ]
    exact (Fintype.sum_prod_type fun x : A × B × C => ‖ψ x‖ ^ 2).symm
  have hlow : (∑ k, weight ψ k) ^ 2 ≤ traceNorm (partialTranspose (pureState ψ)) :=
    sq_sum_weight_le_traceNorm ψ horth
  rw [hAB, hAC, hPtr, hQtr, htrAB, htrAC, hsum] at hcore
  unfold negativity
  linarith

/-- The monogamy inequality for a normalized state with orthogonal rows. -/
theorem monogamy_of_orthogonal (ψ : A × B × C → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (horth : ∀ k l, k ≠ l → ∑ y, ψ (k, y) * star (ψ (l, y)) = 0) :
    negativity (reducedAB ψ) ^ 2 + negativity (reducedAC ψ) ^ 2 ≤
      negativity (pureState ψ) ^ 2 := by
  have hpure : (pureState ψ).trace = 1 := by rw [trace_pureState, hψ, Complex.ofReal_one]
  have hx : 0 ≤ negativity (reducedAB ψ) := negativity_nonneg (by rw [trace_reducedAB, hpure])
  have hy : 0 ≤ negativity (reducedAC ψ) := negativity_nonneg (by rw [trace_reducedAC, hpure])
  set x := negativity (reducedAB ψ)
  set y := negativity (reducedAC ψ)
  set z := negativity (pureState ψ)
  by_cases h0 : x ^ 2 + y ^ 2 = 0
  · rw [h0]
    exact sq_nonneg z
  · have hr : 0 < √(x ^ 2 + y ^ 2) :=
      Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm h0))
    set r := √(x ^ 2 + y ^ 2)
    have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hpq : (x / r) ^ 2 + (y / r) ^ 2 ≤ 1 := by
      rw [div_pow, div_pow, ← add_div, ← hr2, div_self (pow_ne_zero 2 hr.ne')]
    have key := weighted_le ψ hψ horth (div_nonneg hx hr.le) (div_nonneg hy hr.le) hpq
    have h1 : x / r * x + y / r * y = r := by
      field_simp
      nlinarith [hr2]
    have hrz : r ≤ z := by linarith
    rw [← hr2]
    exact pow_le_pow_left₀ hr.le hrz 2

/-- **OQM E32** (Lyu, arXiv:2611.40361v2, Theorem 1). Every normalized pure state of three parties
of arbitrary finite dimensions satisfies `N(A|B)² + N(A|C)² ≤ N(A|BC)²`. -/
theorem negativityMonogamy : NegativityMonogamy := by
  intro dA dB dC ψ hψ
  obtain ⟨U, hU, horth⟩ := exists_rot_orthogonal ψ
  have h1 := negativity_kron_conj hU (reducedAB ψ)
  have h2 := negativity_kron_conj hU (reducedAC ψ)
  have h3 := negativity_kron_conj hU (pureState ψ)
  rw [← reducedAB_rot] at h1
  rw [← reducedAC_rot] at h2
  rw [← pureState_rot] at h3
  rw [← h1, ← h2, ← h3]
  exact monogamy_of_orthogonal (rot U ψ) (by rw [sum_norm_sq_rot hU]; exact hψ) horth

end Monogamy

end E32
