module

public import E32.TraceNorm

/-!
# OQM E32: Schmidt rows and the negativity across `A|BC`

A local unitary `U` on the first party does not change any of the three negativities: the
partial transpose turns `(U ⊗ 1) ρ (Uᴴ ⊗ 1)` into `(Ū ⊗ 1) ρ^{T_A} (Uᵀ ⊗ 1)`, and the trace norm is
unitarily invariant. Diagonalizing the reduced state of `A` gives a unitary after which the rows
`ψ(k, ·)` of the state are orthogonal (`exists_rot_orthogonal`).

For orthogonal rows with norms `s_k`, the matrix `W[(j,y),(i,x)] = w_i(y) conj(w_j(x))` built from
the normalized rows `w_k = ψ(k, ·) / s_k` is a contraction with `Tr(W ψ^{T_A}) = (∑ s_k)²`, so
`(∑ s_k)² ≤ ‖ψ^{T_A}‖₁` (`sq_sum_weight_le_traceNorm`).
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E32

section Conventions

variable {X Y : Type*}

/-- The partial transpose of a Hermitian matrix is Hermitian. -/
theorem isHermitian_partialTranspose {ρ : Matrix (X × Y) (X × Y) ℂ} (h : ρ.IsHermitian) :
    (partialTranspose ρ).IsHermitian := by
  ext p q
  exact h.apply (q.1, p.2) (p.1, q.2)

/-- The partial transpose does not change the trace. -/
theorem trace_partialTranspose [Fintype X] [Fintype Y] (ρ : Matrix (X × Y) (X × Y) ℂ) :
    (partialTranspose ρ).trace = ρ.trace := rfl

end Conventions

section Rotation

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] in
/-- The entries of `(V ⊗ 1) M (W ⊗ 1)`. -/
theorem kron_mul_mul_kron_apply (V W : Matrix X X ℂ) (M : Matrix (X × Y) (X × Y) ℂ)
    (a a' : X) (b b' : Y) :
    ((V ⊗ₖ (1 : Matrix Y Y ℂ)) * M * (W ⊗ₖ (1 : Matrix Y Y ℂ))) (a, b) (a', b') =
      ∑ x, ∑ y, V a x * M (x, b) (y, b') * W y a' := by
  simp only [Matrix.mul_apply, kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

omit [DecidableEq X] in
/-- The partial transpose of `(V ⊗ 1) M (W ⊗ 1)` is `(Wᵀ ⊗ 1) M^{T_X} (Vᵀ ⊗ 1)`. -/
theorem partialTranspose_kron_mul_mul_kron (V W : Matrix X X ℂ) (M : Matrix (X × Y) (X × Y) ℂ) :
    partialTranspose ((V ⊗ₖ (1 : Matrix Y Y ℂ)) * M * (W ⊗ₖ (1 : Matrix Y Y ℂ))) =
      (Wᵀ ⊗ₖ (1 : Matrix Y Y ℂ)) * partialTranspose M * (Vᵀ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [partialTranspose, of_apply]
  rw [kron_mul_mul_kron_apply, kron_mul_mul_kron_apply]
  simp only [transpose_apply, of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- `U ⊗ 1` is unitary for unitary `U`. -/
theorem kron_one_mem_unitaryGroup {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) :
    U ⊗ₖ (1 : Matrix Y Y ℂ) ∈ unitaryGroup (X × Y) ℂ :=
  kronecker_mem_unitary hU (one_mem _)

/-- The negativity is invariant under local unitaries on the first party. -/
theorem negativity_kron_conj {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ)
    (M : Matrix (X × Y) (X × Y) ℂ) :
    negativity ((U ⊗ₖ (1 : Matrix Y Y ℂ)) * M * (Uᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) = negativity M := by
  have h1 : Uᴴ ∈ unitaryGroup X ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hU
  have h2 : (Uᴴ)ᵀ ⊗ₖ (1 : Matrix Y Y ℂ) ∈ unitaryGroup (X × Y) ℂ :=
    kron_one_mem_unitaryGroup (transpose_mem_unitaryGroup_iff.mpr h1)
  have h3 : Uᵀ ⊗ₖ (1 : Matrix Y Y ℂ) ∈ unitaryGroup (X × Y) ℂ :=
    kron_one_mem_unitaryGroup (transpose_mem_unitaryGroup_iff.mpr hU)
  rw [negativity, negativity, partialTranspose_kron_mul_mul_kron, traceNorm_mul_unitary h3,
    traceNorm_unitary_mul h2]

/-- A local unitary does not change the trace. -/
theorem trace_kron_conj {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ)
    (M : Matrix (X × Y) (X × Y) ℂ) :
    ((U ⊗ₖ (1 : Matrix Y Y ℂ)) * M * (Uᴴ ⊗ₖ (1 : Matrix Y Y ℂ))).trace = M.trace := by
  rw [trace_mul_cycle, ← mul_kronecker_mul, Matrix.mul_one, ← star_eq_conjTranspose,
    Unitary.star_mul_self_of_mem hU, one_kronecker_one, Matrix.one_mul]

end Rotation

section Pure

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Apply the matrix `U` to the first party. -/
def rot (U : Matrix A A ℂ) (ψ : A × B × C → ℂ) : A × B × C → ℂ :=
  fun x => ∑ a, U x.1 a * ψ (a, x.2)

omit [DecidableEq A] in
/-- Rotating the first party conjugates the pure state. -/
theorem pureState_rot (U : Matrix A A ℂ) (ψ : A × B × C → ℂ) :
    pureState (rot U ψ) = (U ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) * pureState ψ *
      (Uᴴ ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) := by
  ext ⟨a, y⟩ ⟨a', y'⟩
  rw [kron_mul_mul_kron_apply]
  simp only [pureState, rot, of_apply, conjTranspose_apply, star_sum, star_mul']
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring

omit [DecidableEq A] [DecidableEq C] in
/-- Rotating the first party conjugates the reduced state of `AB`. -/
theorem reducedAB_rot (U : Matrix A A ℂ) (ψ : A × B × C → ℂ) :
    reducedAB (rot U ψ) =
      (U ⊗ₖ (1 : Matrix B B ℂ)) * reducedAB ψ * (Uᴴ ⊗ₖ (1 : Matrix B B ℂ)) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [kron_mul_mul_kron_apply]
  simp only [reducedAB, pureState, rot, of_apply, conjTranspose_apply, star_sum, star_mul']
  simp only [Finset.sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c _ => by ring

omit [DecidableEq A] [DecidableEq B] in
/-- Rotating the first party conjugates the reduced state of `AC`. -/
theorem reducedAC_rot (U : Matrix A A ℂ) (ψ : A × B × C → ℂ) :
    reducedAC (rot U ψ) =
      (U ⊗ₖ (1 : Matrix C C ℂ)) * reducedAC ψ * (Uᴴ ⊗ₖ (1 : Matrix C C ℂ)) := by
  ext ⟨a, c⟩ ⟨a', c'⟩
  rw [kron_mul_mul_kron_apply]
  simp only [reducedAC, pureState, rot, of_apply, conjTranspose_apply, star_sum, star_mul']
  simp only [Finset.sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c _ => by ring

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
/-- The trace of `|ψ⟩⟨ψ|` is `∑ |ψ|²`. -/
theorem trace_pureState (ψ : A × B × C → ℂ) :
    (pureState ψ).trace = ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
  simp [Matrix.trace, pureState, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- A unitary rotation of the first party preserves the norm. -/
theorem sum_norm_sq_rot {U : Matrix A A ℂ} (hU : U ∈ unitaryGroup A ℂ) (ψ : A × B × C → ℂ) :
    ∑ x, ‖rot U ψ x‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
  have h := trace_pureState (rot U ψ)
  rw [pureState_rot, trace_kron_conj hU, trace_pureState] at h
  exact_mod_cast h.symm

omit [DecidableEq B] [DecidableEq C] in
/-- Some unitary on `A` makes the rows `ψ(k, ·)` orthogonal: diagonalize `Ψ Ψᴴ`. -/
theorem exists_rot_orthogonal (ψ : A × B × C → ℂ) :
    ∃ U ∈ unitaryGroup A ℂ, ∀ k l, k ≠ l → ∑ y, rot U ψ (k, y) * star (rot U ψ (l, y)) = 0 := by
  -- Adapted from the diagonalization in the theorem `schmidt` of `lean/math/Purifier.lean` in
  -- Brett Kuprel's Lean library https://github.com/Kuprel/quantum (not part of this repository).
  let Ψ : Matrix A (B × C) ℂ := of fun a y => ψ (a, y)
  have hM : (Ψ * Ψᴴ).IsHermitian := isHermitian_mul_conjTranspose_self Ψ
  have e := hM.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at e
  set V : Matrix A A ℂ := (hM.eigenvectorUnitary : Matrix A A ℂ)
  refine ⟨star V, Unitary.star_mem (SetLike.coe_mem _), fun k l hkl => ?_⟩
  have h1 : ∀ k y, rot (star V) ψ (k, y) = (star V * Ψ) k y := fun k y => by
    simp [rot, Matrix.mul_apply, Ψ]
  have h2 : (star V * Ψ) * (star V * Ψ)ᴴ = star V * (Ψ * Ψᴴ) * V := by
    rw [conjTranspose_mul, ← star_eq_conjTranspose (star V), star_star]
    simp only [Matrix.mul_assoc]
  have h3 := congrFun (congrFun (h2.trans e) k) l
  rw [diagonal_apply_ne _ hkl, Matrix.mul_apply] at h3
  simp only [h1]
  simpa [conjTranspose_apply] using h3

end Pure

section LowerBound

variable {A Y : Type*} [Fintype A] [Fintype Y] [DecidableEq A] [DecidableEq Y]

/-- The norm `s_k = ‖ψ(k, ·)‖` of a row of a vector on `A × Y`. -/
def weight (ψ : A × Y → ℂ) (k : A) : ℝ := √(∑ y, ‖ψ (k, y)‖ ^ 2)

omit [Fintype A] [DecidableEq A] [DecidableEq Y] in
/-- Row norms are nonnegative. -/
theorem weight_nonneg (ψ : A × Y → ℂ) (k : A) : 0 ≤ weight ψ k := Real.sqrt_nonneg _

omit [Fintype A] [DecidableEq A] [DecidableEq Y] in
/-- `s_k² = ∑_y |ψ(k,y)|²`. -/
theorem weight_sq (ψ : A × Y → ℂ) (k : A) : weight ψ k ^ 2 = ∑ y, ‖ψ (k, y)‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [Fintype A] [DecidableEq A] [DecidableEq Y] in
/-- `∑_y conj ψ(k,y) ψ(k,y) = s_k²`. -/
theorem sum_star_mul_self (ψ : A × Y → ℂ) (k : A) :
    ∑ y, star (ψ (k, y)) * ψ (k, y) = ((weight ψ k ^ 2 : ℝ) : ℂ) := by
  rw [weight_sq]
  push_cast
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

/-- The normalized rows `w_k = ψ(k, ·) / s_k`, as the columns of a matrix (zero if `s_k = 0`). -/
def nrows (ψ : A × Y → ℂ) : Matrix Y A ℂ :=
  of fun y k => ψ (k, y) * (((weight ψ k)⁻¹ : ℝ) : ℂ)

/-- The matrix `W[(j,y),(i,x)] = w_i(y) conj(w_j(x))`. It is a contraction when the rows of `ψ` are
orthogonal (`isContraction_swapW`), but not in general. -/
def swapW (ψ : A × Y → ℂ) : Matrix (A × Y) (A × Y) ℂ :=
  of fun p q => nrows ψ p.2 q.1 * star (nrows ψ q.2 p.1)

/-- Real numbers are self-adjoint in `ℂ`. -/
theorem star_ofReal' (r : ℝ) : star (r : ℂ) = r := Complex.conj_ofReal r

omit [Fintype A] [DecidableEq A] [DecidableEq Y] in
/-- The Gram matrix of the normalized rows. -/
theorem gram_nrows_apply (ψ : A × Y → ℂ) (k l : A) :
    ((nrows ψ)ᴴ * nrows ψ) k l =
      (((weight ψ k)⁻¹ * (weight ψ l)⁻¹ : ℝ) : ℂ) * ∑ y, star (ψ (k, y)) * ψ (l, y) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, nrows, of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [star_mul', star_ofReal']
  push_cast
  ring

omit [DecidableEq A] [DecidableEq Y] in
/-- For orthogonal rows the Gram matrix `O = wᴴ w` is a diagonal projection with `w O = w`. -/
theorem nrows_mul_gram (ψ : A × Y → ℂ)
    (horth : ∀ k l, k ≠ l → ∑ y, ψ (k, y) * star (ψ (l, y)) = 0) :
    nrows ψ * ((nrows ψ)ᴴ * nrows ψ) = nrows ψ := by
  ext y l
  rw [Matrix.mul_apply, Finset.sum_eq_single l]
  · rw [gram_nrows_apply, sum_star_mul_self]
    by_cases h : weight ψ l = 0
    · simp [nrows, h]
    · have h1 : ((weight ψ l)⁻¹ * (weight ψ l)⁻¹ : ℝ) * weight ψ l ^ 2 = 1 := by
        field_simp
      rw [← Complex.ofReal_mul, h1, Complex.ofReal_one, mul_one]
  · intro k _ hkl
    have h : ∑ y, star (ψ (k, y)) * ψ (l, y) = 0 := by
      rw [← horth l k (Ne.symm hkl)]
      exact Finset.sum_congr rfl fun y _ => mul_comm _ _
    rw [gram_nrows_apply, h, mul_zero, mul_zero]
  · simp

omit [DecidableEq A] [DecidableEq Y] in
/-- `Wᴴ W = O ⊗ (w wᴴ)`. -/
theorem conjTranspose_swapW_mul_self (ψ : A × Y → ℂ) :
    (swapW ψ)ᴴ * swapW ψ = ((nrows ψ)ᴴ * nrows ψ) ⊗ₖ (nrows ψ * (nrows ψ)ᴴ) := by
  ext ⟨i, x⟩ ⟨l, x'⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, kronecker_apply, swapW, of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul', star_star]
  ring

/-- For orthogonal rows `Wᴴ W` is a projection, so `W` is a contraction. -/
theorem isContraction_swapW (ψ : A × Y → ℂ)
    (horth : ∀ k l, k ≠ l → ∑ y, ψ (k, y) * star (ψ (l, y)) = 0) :
    IsContraction (swapW ψ) := by
  have hE : ((swapW ψ)ᴴ * swapW ψ) * ((swapW ψ)ᴴ * swapW ψ) = (swapW ψ)ᴴ * swapW ψ := by
    rw [conjTranspose_swapW_mul_self, ← mul_kronecker_mul]
    congr 1
    · rw [Matrix.mul_assoc, nrows_mul_gram ψ horth]
    · calc nrows ψ * (nrows ψ)ᴴ * (nrows ψ * (nrows ψ)ᴴ)
          = (nrows ψ * ((nrows ψ)ᴴ * nrows ψ)) * (nrows ψ)ᴴ := by simp only [Matrix.mul_assoc]
        _ = nrows ψ * (nrows ψ)ᴴ := by rw [nrows_mul_gram ψ horth]
  set E := (swapW ψ)ᴴ * swapW ψ with hEdef
  have hEh : Eᴴ = E := by rw [hEdef, conjTranspose_mul, conjTranspose_conjTranspose]
  have h1 : 1 - E = (1 - E)ᴴ * (1 - E) := by
    rw [conjTranspose_sub, conjTranspose_one, hEh, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hE, sub_self, sub_zero]
  unfold IsContraction
  rw [← hEdef, h1]
  exact posSemidef_conjTranspose_mul_self _

omit [Fintype A] [DecidableEq A] [DecidableEq Y] in
/-- `⟨w_k, ψ(k, ·)⟩ = s_k`. -/
theorem sum_star_nrows_mul (ψ : A × Y → ℂ) (k : A) :
    ∑ y, star (nrows ψ y k) * ψ (k, y) = (weight ψ k : ℂ) := by
  have h : ∑ y, star (nrows ψ y k) * ψ (k, y) =
      (((weight ψ k)⁻¹ : ℝ) : ℂ) * ∑ y, star (ψ (k, y)) * ψ (k, y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [nrows, of_apply, star_mul', star_ofReal']
    ring
  rw [h, sum_star_mul_self, ← Complex.ofReal_mul]
  congr 1
  by_cases hk : weight ψ k = 0
  · simp [hk]
  · field_simp

omit [Fintype A] [DecidableEq A] [DecidableEq Y] in
/-- `⟨ψ(k, ·), w_k⟩ = s_k`. -/
theorem sum_nrows_mul_star (ψ : A × Y → ℂ) (k : A) :
    ∑ y, nrows ψ y k * star (ψ (k, y)) = (weight ψ k : ℂ) := by
  have h := congrArg star (sum_star_nrows_mul ψ k)
  rw [star_sum, star_ofReal'] at h
  rw [← h]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [star_mul', star_star]

omit [DecidableEq A] [DecidableEq Y] in
/-- `Tr(W ψ^{T_A}) = (∑ s_k)²`. -/
theorem trace_swapW_mul (ψ : A × Y → ℂ) :
    (swapW ψ * partialTranspose (of fun p q => ψ p * star (ψ q))).trace =
      (((∑ k, weight ψ k) ^ 2 : ℝ) : ℂ) := by
  have key : ∀ j i, ∑ y, ∑ x, nrows ψ y i * star (nrows ψ x j) * (ψ (j, x) * star (ψ (i, y))) =
      (weight ψ i : ℂ) * weight ψ j := by
    intro j i
    rw [← sum_nrows_mul_star ψ i, ← sum_star_nrows_mul ψ j, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, swapW,
    partialTranspose, of_apply]
  calc _ = ∑ j, ∑ i, ∑ y, ∑ x,
        nrows ψ y i * star (nrows ψ x j) * (ψ (j, x) * star (ψ (i, y))) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, ∑ i, (weight ψ i : ℂ) * weight ψ j := by simp only [key]
    _ = _ := by
        push_cast
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_comm

/-- The lower bound `(∑ s_k)² ≤ ‖ψ^{T_A}‖₁` for orthogonal rows. -/
theorem sq_sum_weight_le_traceNorm (ψ : A × Y → ℂ)
    (horth : ∀ k l, k ≠ l → ∑ y, ψ (k, y) * star (ψ (l, y)) = 0) :
    (∑ k, weight ψ k) ^ 2 ≤ traceNorm (partialTranspose (of fun p q => ψ p * star (ψ q))) := by
  have h := norm_trace_mul_le (isContraction_swapW ψ horth)
    (partialTranspose (of fun p q => ψ p * star (ψ q)))
  rwa [trace_swapW_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h

end LowerBound

end E32
