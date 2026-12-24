module

public import E32.Defs

/-!
# Helpers for the trace norm: singular values and the spectral theorem

The spectral theorem for the Hermitian matrix `Mᴴ M` gives a singular value decomposition
`M = W diag(s) Vᴴ` (`exists_svd`): `V` is the unitary of eigenvectors of `Mᴴ M`, the `s i` are the
square roots of its eigenvalues, and `W = M V diag(s)⁻¹` (with `0⁻¹ = 0`) has orthonormal columns
where `s i ≠ 0` and zero columns elsewhere. We also record the bound of the Frobenius norm by the
trace norm, the spectral theorem in plain matrix form, and the real part of the trace of a
Hermitian matrix as the sum of its eigenvalues. `E32/TraceNorm.lean` builds on these.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace E32

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Singular value decomposition: `M = W diag(s) Vᴴ` with `V` unitary, `Wᴴ W` the projector on the
indices with `s i ≠ 0`, and `s i ≥ 0` the singular values, whose sum is the trace norm. -/
theorem exists_svd (M : Matrix m n ℂ) :
    ∃ (W : Matrix m n ℂ) (V : Matrix n n ℂ) (s : n → ℝ), V ∈ unitaryGroup n ℂ ∧ (∀ i, 0 ≤ s i) ∧
      Wᴴ * W = diagonal (fun i => if s i = 0 then 0 else 1) ∧
      M = W * diagonal (fun i => (s i : ℂ)) * Vᴴ ∧ ∑ i, s i = traceNorm M := by
  have hH := isHermitian_conjTranspose_mul_self M
  have hl : ∀ i, 0 ≤ hH.eigenvalues i := eigenvalues_conjTranspose_mul_self_nonneg M
  obtain ⟨V, hV⟩ : ∃ V : Matrix n n ℂ, V = hH.eigenvectorUnitary := ⟨_, rfl⟩
  have hVu : V ∈ unitaryGroup n ℂ := hV ▸ hH.eigenvectorUnitary.2
  have hVV : V * Vᴴ = 1 := mem_unitaryGroup_iff.1 hVu
  have hN : (M * V)ᴴ * (M * V) = diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) := by
    have h := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, ← hV, star_eq_conjTranspose] at h
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, ← Matrix.mul_assoc, h]
    rfl
  have hs2 : ∀ i, √(hH.eigenvalues i) * √(hH.eigenvalues i) = hH.eigenvalues i :=
    fun i => Real.mul_self_sqrt (hl i)
  refine ⟨M * V * diagonal (fun i => (((√(hH.eigenvalues i))⁻¹ : ℝ) : ℂ)), V,
    fun i => √(hH.eigenvalues i), hVu, fun i => Real.sqrt_nonneg _, ?_, ?_, rfl⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (M * V), hN,
      diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
    split_ifs with h
    · simp [h]
    · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
      congr 1
      rw [mul_left_comm, ← mul_inv, hs2 i]
      exact mul_inv_cancel₀ fun h0 => h (by rw [h0, Real.sqrt_zero])
  · have hcol : M * V * diagonal (fun i => (((√(hH.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
        diagonal (fun i => ((√(hH.eigenvalues i) : ℝ) : ℂ)) = M * V := by
      rw [Matrix.mul_assoc, diagonal_mul_diagonal]
      ext k i
      rw [mul_diagonal, ← Complex.ofReal_mul]
      by_cases h : √(hH.eigenvalues i) = 0
      · have h0 : hH.eigenvalues i = 0 := by rw [← hs2 i, h, mul_zero]
        have h1 : ∑ j, ‖(M * V) j i‖ ^ 2 = 0 := by
          have := congrFun (congrFun hN i) i
          rw [diagonal_apply_eq, h0, Matrix.mul_apply] at this
          simp only [conjTranspose_apply, RCLike.star_def, Complex.conj_mul'] at this
          exact_mod_cast this
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h1 k
          (Finset.mem_univ k)
        have h3 : (M * V) k i = 0 := by simpa using h2
        rw [h3, zero_mul]
      · rw [inv_mul_cancel₀ h, Complex.ofReal_one, mul_one]
    rw [hcol, Matrix.mul_assoc, hVV, Matrix.mul_one]

/-- The Frobenius norm is at most the trace norm. -/
theorem sum_norm_sq_le_traceNorm_sq (M : Matrix m n ℂ) :
    ∑ i, ∑ j, ‖M i j‖ ^ 2 ≤ traceNorm M ^ 2 := by
  have hH := isHermitian_conjTranspose_mul_self M
  have h1 : ∑ i, ∑ j, ‖M i j‖ ^ 2 = ∑ i, hH.eigenvalues i := by
    have h := hH.trace_eq_sum_eigenvalues
    have h2 : (Mᴴ * M).trace = ∑ j, ∑ i, ((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
      simp [Matrix.trace, Matrix.mul_apply, Complex.conj_mul']
    rw [h2] at h
    have h3 := congrArg Complex.re h
    simp only [Complex.re_sum, Complex.ofReal_re] at h3
    rw [Finset.sum_comm]
    exact h3
  rw [h1]
  calc ∑ i, hH.eigenvalues i = ∑ i, √(hH.eigenvalues i) ^ 2 :=
        Finset.sum_congr rfl fun i _ =>
          (Real.sq_sqrt (eigenvalues_conjTranspose_mul_self_nonneg M i)).symm
    _ ≤ (∑ i, √(hH.eigenvalues i)) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => Real.sqrt_nonneg _

/-- The spectral theorem in plain matrix form. -/
theorem hermitian_eq_mul {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    H = (hH.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => (hH.eigenvalues i : ℂ)) *
      (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rfl

/-- The real part of the trace of a Hermitian matrix is the sum of its eigenvalues. -/
theorem re_trace_eq_sum_eigenvalues {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    H.trace.re = ∑ i, hH.eigenvalues i := by
  rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

end E32
