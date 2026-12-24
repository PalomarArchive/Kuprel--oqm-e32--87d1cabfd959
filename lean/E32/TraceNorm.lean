module

public import E32.TraceNormAux

/-!
# The trace norm of complex matrices

Duality with contractions, the norm properties, invariance, the Schmidt form, and the variational
formula for Hermitian matrices.

The route: the spectral theorem for `Mᴴ M` gives a singular value decomposition
`M = W diag(s) Vᴴ` (`exists_svd`, proved in `E32/TraceNormAux.lean`), where `V` is unitary,
`Wᴴ W` is a diagonal projector and the `s i` are the singular values. Diagonal entries of a
contraction have modulus at most `1`, so the decomposition gives the duality
`‖M‖₁ = max |Tr(W M)|` over contractions `W` (`norm_trace_mul_le` and
`exists_contraction_trace_eq`), and almost everything else follows from duality: the norm
properties, the monotonicity under contractions and the invariance under unitaries, transposes
and relabelling, and the values on rank-one matrices and Kronecker products. For Hermitian `H`
the spectral theorem gives `‖H‖₁ = ∑ |λ i|`, and the projector on the negative eigenspace attains
the variational formula for the negative part (`exists_effect`, `neg_le_effect`).
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E32

-- The statements below are a fixed interface: they keep the instance arguments they were given.
set_option linter.unusedSectionVars false

variable {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
  [DecidableEq m] [DecidableEq n] [DecidableEq m'] [DecidableEq n']

/-! ### Contractions -/

/-- `W` is a contraction: `Wᴴ W ≤ 1`. -/
def IsContraction (W : Matrix m n ℂ) : Prop := (1 - Wᴴ * W).PosSemidef

/-- The adjoint of a contraction is a contraction, because
`1 - W Wᴴ = (1 - W Wᴴ)ᴴ (1 - W Wᴴ) + W (1 - Wᴴ W) Wᴴ`. -/
theorem IsContraction.conjTranspose {W : Matrix m n ℂ} (hW : IsContraction W) :
    IsContraction Wᴴ := by
  have h : 1 - Wᴴᴴ * Wᴴ = (1 - W * Wᴴ)ᴴ * (1 - W * Wᴴ) + W * (1 - Wᴴ * W) * Wᴴ := by
    simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    abel
  unfold IsContraction
  rw [h]
  exact (posSemidef_conjTranspose_mul_self _).add (PosSemidef.mul_mul_conjTranspose_same hW W)

/-- A product of contractions is a contraction. -/
theorem IsContraction.mul {V : Matrix m' m ℂ} {W : Matrix m n ℂ} (hV : IsContraction V)
    (hW : IsContraction W) : IsContraction (V * W) := by
  have h : 1 - (V * W)ᴴ * (V * W) = (1 - Wᴴ * W) + Wᴴ * (1 - Vᴴ * V) * W := by
    simp only [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  unfold IsContraction
  rw [h]
  exact PosSemidef.add hW (PosSemidef.conjTranspose_mul_mul_same hV W)

/-- A unitary matrix is a contraction. -/
theorem isContraction_of_mem_unitaryGroup {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    IsContraction U := by
  have h : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  unfold IsContraction
  rw [h, sub_self]
  exact PosSemidef.zero

/-- The transpose of a contraction is a contraction. -/
theorem IsContraction.transpose {W : Matrix m n ℂ} (hW : IsContraction W) : IsContraction Wᵀ := by
  have h := PosSemidef.transpose hW.conjTranspose
  rwa [transpose_sub, transpose_one, transpose_mul, conjTranspose_conjTranspose,
    ← conjTranspose_transpose_eq_transpose_conjTranspose] at h

/-- Relabelling rows and columns keeps a contraction a contraction. -/
theorem IsContraction.submatrix_equiv {W : Matrix m n ℂ} (hW : IsContraction W) (e : m' ≃ m)
    (f : n' ≃ n) : IsContraction (W.submatrix e f) := by
  have h : 1 - (W.submatrix e f)ᴴ * W.submatrix e f = (1 - Wᴴ * W).submatrix f f := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv]
    ext i j
    simp [Matrix.sub_apply, Matrix.one_apply]
  unfold IsContraction
  rw [h]
  exact PosSemidef.submatrix hW f

/-- A diagonal matrix with entries of modulus at most `1` is a contraction. -/
theorem isContraction_diagonal {d : n → ℂ} (hd : ∀ i, ‖d i‖ ≤ 1) : IsContraction (diagonal d) := by
  have h : 1 - (diagonal d)ᴴ * diagonal d = diagonal fun i => ((1 - ‖d i‖ ^ 2 : ℝ) : ℂ) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one, diagonal_sub]
    congr 1
    funext i
    simp [Complex.conj_mul']
  unfold IsContraction
  rw [h, posSemidef_diagonal_iff]
  intro i
  have : ‖d i‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hd i)
  exact_mod_cast sub_nonneg.2 this

/-- A Kronecker product of contractions is a contraction. -/
theorem IsContraction.kronecker {W : Matrix m n ℂ} {W' : Matrix m' n' ℂ} (hW : IsContraction W)
    (hW' : IsContraction W') : IsContraction (W ⊗ₖ W') := by
  have h : 1 - (W ⊗ₖ W')ᴴ * (W ⊗ₖ W') =
      (1 - Wᴴ * W) ⊗ₖ (1 : Matrix n' n' ℂ) + (Wᴴ * W) ⊗ₖ (1 - W'ᴴ * W') := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← one_kronecker_one]
    ext ⟨i, i'⟩ ⟨j, j'⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, kronecker_apply]
    ring
  unfold IsContraction
  rw [h]
  exact (PosSemidef.kronecker hW PosSemidef.one).add
    ((posSemidef_conjTranspose_mul_self W).kronecker hW')

/-- A contraction does not increase the Euclidean length. -/
theorem IsContraction.sum_norm_sq_mulVec_le {W : Matrix m n ℂ} (hW : IsContraction W) (x : n → ℂ) :
    ∑ i, ‖(W *ᵥ x) i‖ ^ 2 ≤ ∑ j, ‖x j‖ ^ 2 := by
  have h := PosSemidef.dotProduct_mulVec_nonneg hW x
  have h2 : star x ⬝ᵥ (1 - Wᴴ * W) *ᵥ x =
      ((∑ j, ‖x j‖ ^ 2 - ∑ i, ‖(W *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
    rw [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_conjTranspose, star_star]
    simp [dotProduct, Complex.conj_mul']
  rw [h2] at h
  exact sub_nonneg.1 (by exact_mod_cast h)

/-- The diagonal entries of a contraction have modulus at most `1`. -/
theorem IsContraction.norm_diag_le {W : Matrix n n ℂ} (hW : IsContraction W) (i : n) :
    ‖W i i‖ ≤ 1 := by
  have h := hW.sum_norm_sq_mulVec_le (Pi.single i 1)
  have h1 : ∑ j, ‖(Pi.single i 1 : n → ℂ) j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single i] <;> simp +contextual
  have h2 : ‖W i i‖ ^ 2 ≤ ∑ k, ‖(W *ᵥ Pi.single i 1) k‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun k => ‖(W *ᵥ Pi.single i 1) k‖ ^ 2) (fun k _ => by positivity) (Finset.mem_univ i))
    simp
  rw [h1] at h
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 (h2.trans h)

/-- `|Tr(W diag(d))| ≤ ∑ |d i|` for a contraction `W`. -/
theorem IsContraction.norm_trace_mul_diagonal_le {W : Matrix n n ℂ} (hW : IsContraction W)
    (d : n → ℂ) : ‖(W * diagonal d).trace‖ ≤ ∑ i, ‖d i‖ := by
  simp only [Matrix.trace, diag_apply, mul_diagonal]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hW.norm_diag_le i)

/-! ### Duality -/

/-- The left factor of `exists_svd` is a contraction. -/
theorem isContraction_of_eq_diagonal {W : Matrix m n ℂ} {s : n → ℝ}
    (h : Wᴴ * W = diagonal (fun i => if s i = 0 then 0 else 1)) : IsContraction W := by
  unfold IsContraction
  rw [h, ← diagonal_one, diagonal_sub, posSemidef_diagonal_iff]
  intro i
  split_ifs <;> simp

/-- The trace norm is nonnegative. -/
theorem traceNorm_nonneg (M : Matrix m n ℂ) : 0 ≤ traceNorm M :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- Duality, the upper bound: `|Tr(W M)| ≤ ‖M‖₁` for every contraction `W`. -/
theorem norm_trace_mul_le {W : Matrix n m ℂ} (hW : IsContraction W) (M : Matrix m n ℂ) :
    ‖(W * M).trace‖ ≤ traceNorm M := by
  obtain ⟨X, V, s, hV, hs, hX, hM, hsum⟩ := exists_svd M
  have h : (W * M).trace = (Vᴴ * W * X * diagonal (fun i => (s i : ℂ))).trace := by
    conv_lhs => rw [hM, ← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hc : IsContraction (Vᴴ * W * X) :=
    ((isContraction_of_mem_unitaryGroup hV).conjTranspose.mul hW).mul
      (isContraction_of_eq_diagonal hX)
  rw [h, ← hsum]
  refine (hc.norm_trace_mul_diagonal_le _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_of_nonneg (hs i)]

/-- Duality, attained: some contraction `W` has `Tr(W M) = ‖M‖₁`. -/
theorem exists_contraction_trace_eq (M : Matrix m n ℂ) :
    ∃ W : Matrix n m ℂ, IsContraction W ∧ (W * M).trace = (traceNorm M : ℂ) := by
  obtain ⟨X, V, s, hV, hs, hX, hM, hsum⟩ := exists_svd M
  refine ⟨V * Xᴴ, (isContraction_of_mem_unitaryGroup hV).mul
    (isContraction_of_eq_diagonal hX).conjTranspose, ?_⟩
  have hVV : Vᴴ * V = 1 := mem_unitaryGroup_iff'.1 hV
  have h : (V * Xᴴ * M).trace = (Xᴴ * X * diagonal (fun i => (s i : ℂ))).trace := by
    conv_lhs => rw [hM, ← Matrix.mul_assoc, trace_mul_comm]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
  rw [h, hX, diagonal_mul_diagonal, trace_diagonal, ← hsum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h0 <;> simp [h0]

/-- To bound the trace norm of `M` it is enough to bound `|Tr(W M)|` for all contractions `W`. -/
theorem traceNorm_le_of_forall {M : Matrix m n ℂ} {c : ℝ}
    (h : ∀ W : Matrix n m ℂ, IsContraction W → ‖(W * M).trace‖ ≤ c) : traceNorm M ≤ c := by
  obtain ⟨W, hW, hWM⟩ := exists_contraction_trace_eq M
  have := h W hW
  rwa [hWM, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg M)] at this

/-! ### Norm properties -/

/-- The trace norm of the zero matrix is `0`. -/
theorem traceNorm_zero : traceNorm (0 : Matrix m n ℂ) = 0 :=
  le_antisymm (traceNorm_le_of_forall fun W _ => by simp) (traceNorm_nonneg _)

/-- Scaling by `c` multiplies the trace norm by at most `|c|`. -/
theorem traceNorm_smul_le (c : ℂ) (M : Matrix m n ℂ) :
    traceNorm (c • M) ≤ ‖c‖ * traceNorm M :=
  traceNorm_le_of_forall fun W hW => by
    rw [Matrix.mul_smul, trace_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_trace_mul_le hW M) (norm_nonneg c)

/-- The trace norm is absolutely homogeneous. -/
theorem traceNorm_smul (c : ℂ) (M : Matrix m n ℂ) : traceNorm (c • M) = ‖c‖ * traceNorm M := by
  refine le_antisymm (traceNorm_smul_le c M) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp [traceNorm_nonneg]
  · have h := traceNorm_smul_le c⁻¹ (c • M)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h
    rwa [← div_eq_inv_mul, le_div_iff₀' (norm_pos_iff.2 hc)] at h

/-- The triangle inequality. -/
theorem traceNorm_add_le (M M' : Matrix m n ℂ) :
    traceNorm (M + M') ≤ traceNorm M + traceNorm M' :=
  traceNorm_le_of_forall fun W hW => by
    rw [Matrix.mul_add, trace_add]
    exact (norm_add_le _ _).trans (add_le_add (norm_trace_mul_le hW M) (norm_trace_mul_le hW M'))

/-- The triangle inequality for finite sums. -/
theorem traceNorm_sum_le {ι : Type*} (s : Finset ι) (M : ι → Matrix m n ℂ) :
    traceNorm (∑ i ∈ s, M i) ≤ ∑ i ∈ s, traceNorm (M i) :=
  traceNorm_le_of_forall fun W hW => by
    rw [Matrix.mul_sum, trace_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_trace_mul_le hW (M i))

/-! ### Contractions, unitaries, transposes, relabelling -/

/-- Multiplying by a contraction on the left does not increase the trace norm. -/
theorem traceNorm_contraction_mul_le {W : Matrix m' m ℂ} (hW : IsContraction W)
    (M : Matrix m n ℂ) : traceNorm (W * M) ≤ traceNorm M :=
  traceNorm_le_of_forall fun V hV => by
    rw [← Matrix.mul_assoc]
    exact norm_trace_mul_le (hV.mul hW) M

/-- Multiplying by a contraction on the right does not increase the trace norm. -/
theorem traceNorm_mul_contraction_le {W : Matrix n n' ℂ} (hW : IsContraction W)
    (M : Matrix m n ℂ) : traceNorm (M * W) ≤ traceNorm M :=
  traceNorm_le_of_forall fun V hV => by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
    exact norm_trace_mul_le (hW.mul hV) M

/-- The trace norm is invariant under unitaries on the left. -/
theorem traceNorm_unitary_mul {U : Matrix m m ℂ} (hU : U ∈ unitaryGroup m ℂ) (M : Matrix m n ℂ) :
    traceNorm (U * M) = traceNorm M := by
  have hc := isContraction_of_mem_unitaryGroup hU
  refine le_antisymm (traceNorm_contraction_mul_le hc M) ?_
  have h := traceNorm_contraction_mul_le hc.conjTranspose (U * M)
  rwa [← Matrix.mul_assoc, show Uᴴ * U = 1 from mem_unitaryGroup_iff'.1 hU, Matrix.one_mul] at h

/-- The trace norm is invariant under unitaries on the right. -/
theorem traceNorm_mul_unitary {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (M : Matrix m n ℂ) :
    traceNorm (M * U) = traceNorm M := by
  have hc := isContraction_of_mem_unitaryGroup hU
  refine le_antisymm (traceNorm_mul_contraction_le hc M) ?_
  have h := traceNorm_mul_contraction_le hc.conjTranspose (M * U)
  rwa [Matrix.mul_assoc, show U * Uᴴ = 1 from mem_unitaryGroup_iff.1 hU, Matrix.mul_one] at h

/-- Taking the adjoint does not increase the trace norm. -/
theorem traceNorm_conjTranspose_le (M : Matrix m n ℂ) : traceNorm Mᴴ ≤ traceNorm M :=
  traceNorm_le_of_forall fun W hW => by
    rw [← norm_star, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      trace_mul_comm]
    exact norm_trace_mul_le hW.conjTranspose M

/-- The adjoint has the same trace norm. -/
theorem traceNorm_conjTranspose (M : Matrix m n ℂ) : traceNorm Mᴴ = traceNorm M :=
  le_antisymm (traceNorm_conjTranspose_le M) (by simpa using traceNorm_conjTranspose_le Mᴴ)

/-- Transposing does not increase the trace norm. -/
theorem traceNorm_transpose_le (M : Matrix m n ℂ) : traceNorm Mᵀ ≤ traceNorm M :=
  traceNorm_le_of_forall fun W hW => by
    rw [← trace_transpose, transpose_mul, transpose_transpose, trace_mul_comm]
    exact norm_trace_mul_le hW.transpose M

/-- The transpose has the same trace norm. -/
theorem traceNorm_transpose (M : Matrix m n ℂ) : traceNorm Mᵀ = traceNorm M :=
  le_antisymm (traceNorm_transpose_le M) (by simpa using traceNorm_transpose_le Mᵀ)

/-- The entrywise complex conjugate has the same trace norm. -/
theorem traceNorm_map_star (M : Matrix m n ℂ) : traceNorm (M.map star) = traceNorm M := by
  rw [← conjTranspose_transpose, traceNorm_transpose, traceNorm_conjTranspose]

/-- Relabelling rows and columns does not increase the trace norm. -/
theorem traceNorm_submatrix_equiv_le (M : Matrix m n ℂ) (e : m' ≃ m) (f : n' ≃ n) :
    traceNorm (M.submatrix e f) ≤ traceNorm M :=
  traceNorm_le_of_forall fun W hW => by
    have h : W * M.submatrix e f = (W.submatrix f.symm e.symm * M).submatrix f f := by
      rw [← submatrix_mul_equiv _ _ _ e _, submatrix_submatrix, Equiv.symm_comp_self,
        Equiv.symm_comp_self, submatrix_id_id]
    have h2 : (W * M.submatrix e f).trace = (W.submatrix f.symm e.symm * M).trace := by
      rw [h]
      exact f.sum_comp fun i => (W.submatrix f.symm e.symm * M) i i
    rw [h2]
    exact norm_trace_mul_le (hW.submatrix_equiv f.symm e.symm) M

/-- Relabelling rows and columns does not change the trace norm. -/
theorem traceNorm_submatrix_equiv (M : Matrix m n ℂ) (e : m' ≃ m) (f : n' ≃ n) :
    traceNorm (M.submatrix e f) = traceNorm M := by
  refine le_antisymm (traceNorm_submatrix_equiv_le M e f) ?_
  simpa using traceNorm_submatrix_equiv_le (M.submatrix e f) e.symm f.symm

/-! ### Diagonal, rank-one and Kronecker products -/

/-- The trace norm of `X diag(d) Y` for contractions `X`, `Y` is at most `∑ |d i|`. -/
theorem traceNorm_mul_diagonal_mul_le {X : Matrix m n ℂ} {Y : Matrix n n' ℂ} (hX : IsContraction X)
    (hY : IsContraction Y) (d : n → ℂ) : traceNorm (X * diagonal d * Y) ≤ ∑ i, ‖d i‖ :=
  (traceNorm_mul_contraction_le hY _).trans <| (traceNorm_contraction_mul_le hX _).trans <|
    traceNorm_le_of_forall fun _ hW => hW.norm_trace_mul_diagonal_le d

/-- The trace norm of a diagonal matrix is the sum of the moduli of its entries. -/
theorem traceNorm_diagonal (d : n → ℂ) : traceNorm (diagonal d) = ∑ i, ‖d i‖ := by
  refine le_antisymm (traceNorm_le_of_forall fun _ hW => hW.norm_trace_mul_diagonal_le d) ?_
  have hW : IsContraction (diagonal fun i => star (d i) / ‖d i‖) :=
    isContraction_diagonal fun i => by
      rw [norm_div, norm_star, Complex.norm_real, norm_norm]
      exact div_self_le_one _
  have h : (diagonal (fun i => star (d i) / ‖d i‖) * diagonal d).trace =
      ((∑ i, ‖d i‖ : ℝ) : ℂ) := by
    rw [diagonal_mul_diagonal, trace_diagonal, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases eq_or_ne (d i) 0 with h0 | h0
    · simp [h0]
    · have h1 : (‖d i‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
      rw [div_mul_eq_mul_div, RCLike.star_def, Complex.conj_mul', sq, mul_div_assoc, div_self h1,
        mul_one]
  have h2 := norm_trace_mul_le hW (diagonal d)
  rwa [h, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)] at h2

/-- The trace norm of the rank-one matrix `u vᵀ` is `‖u‖ ‖v‖`. -/
theorem traceNorm_vecMulVec (u : m → ℂ) (v : n → ℂ) :
    traceNorm (vecMulVec u v) = √(∑ i, ‖u i‖ ^ 2) * √(∑ j, ‖v j‖ ^ 2) := by
  refine le_antisymm (traceNorm_le_of_forall fun W hW => ?_) ?_
  · rw [mul_vecMulVec, trace_vecMulVec, dotProduct]
    calc ‖∑ i, (W *ᵥ u) i * v i‖ ≤ ∑ i, ‖(W *ᵥ u) i‖ * ‖v i‖ :=
          (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _))
      _ ≤ √(∑ i, ‖(W *ᵥ u) i‖ ^ 2) * √(∑ i, ‖v i‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ √(∑ i, ‖u i‖ ^ 2) * √(∑ j, ‖v j‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hW.sum_norm_sq_mulVec_le u))
            (Real.sqrt_nonneg _)
  · have h := sum_norm_sq_le_traceNorm_sq (vecMulVec u v)
    have h1 : ∑ i, ∑ j, ‖vecMulVec u v i j‖ ^ 2 = (∑ i, ‖u i‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 := by
      simp only [vecMulVec_apply, norm_mul, mul_pow, Finset.sum_mul_sum]
    rw [h1] at h
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => by positivity)]
    exact Real.sqrt_le_iff.2 ⟨traceNorm_nonneg _, h⟩

/-- The trace norm is multiplicative on Kronecker products. -/
theorem traceNorm_kronecker (M : Matrix m n ℂ) (M' : Matrix m' n' ℂ) :
    traceNorm (M ⊗ₖ M') = traceNorm M * traceNorm M' := by
  refine le_antisymm ?_ ?_
  · obtain ⟨X, V, s, hV, hs, hX, hM, hsum⟩ := exists_svd M
    obtain ⟨X', V', s', hV', hs', hX', hM', hsum'⟩ := exists_svd M'
    have h : M ⊗ₖ M' = (X ⊗ₖ X') * diagonal (fun p : n × n' => (s p.1 : ℂ) * (s' p.2 : ℂ)) *
        (Vᴴ ⊗ₖ V'ᴴ) := by
      conv_lhs => rw [hM, hM']
      rw [mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal]
    rw [h]
    refine (traceNorm_mul_diagonal_mul_le
      ((isContraction_of_eq_diagonal hX).kronecker (isContraction_of_eq_diagonal hX'))
      ((isContraction_of_mem_unitaryGroup hV).conjTranspose.kronecker
        (isContraction_of_mem_unitaryGroup hV').conjTranspose) _).trans (le_of_eq ?_)
    rw [← hsum, ← hsum', Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hs i),
      Real.norm_of_nonneg (hs' j)]
  · obtain ⟨W, hW, hWM⟩ := exists_contraction_trace_eq M
    obtain ⟨W', hW', hWM'⟩ := exists_contraction_trace_eq M'
    have h := norm_trace_mul_le (hW.kronecker hW') (M ⊗ₖ M')
    rwa [← mul_kronecker_mul, trace_kronecker, hWM, hWM', norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg _),
      Real.norm_of_nonneg (traceNorm_nonneg _)] at h

/-- Schmidt form: `M` is a combination of `|u⟩⟨v̄|` for unit vectors, with nonnegative weights that
sum to the trace norm. -/
theorem exists_schmidt [Nonempty m] (M : Matrix m n ℂ) :
    ∃ (s : n → ℝ) (u : n → m → ℂ) (v : n → n → ℂ), (∀ k, 0 ≤ s k) ∧ (∀ k, ∑ i, ‖u k i‖ ^ 2 = 1) ∧
      (∀ k, ∑ j, ‖v k j‖ ^ 2 = 1) ∧ M = ∑ k, (s k : ℂ) • vecMulVec (u k) (v k) ∧
      ∑ k, s k = traceNorm M := by
  obtain ⟨X, V, s, hV, hs, hX, hM, hsum⟩ := exists_svd M
  obtain ⟨i₀⟩ := ‹Nonempty m›
  refine ⟨s, fun k => if s k = 0 then Pi.single i₀ 1 else fun i => X i k, fun k j => Vᴴ k j, hs,
    fun k => ?_, fun k => ?_, ?_, hsum⟩
  · by_cases h : s k = 0
    · simp only [h, ite_true]
      rw [Finset.sum_eq_single i₀] <;> simp +contextual
    · simp only [h, ite_false]
      have := congrFun (congrFun hX k) k
      rw [diagonal_apply_eq, ite_eq_right h, Matrix.mul_apply] at this
      simp only [conjTranspose_apply, RCLike.star_def, Complex.conj_mul'] at this
      exact_mod_cast this
  · have hVV : Vᴴ * V = 1 := mem_unitaryGroup_iff'.1 hV
    have := congrFun (congrFun hVV k) k
    rw [one_apply_eq, Matrix.mul_apply] at this
    simp only [conjTranspose_apply, RCLike.star_def, Complex.conj_mul'] at this
    simp only [conjTranspose_apply, norm_star]
    exact_mod_cast this
  · conv_lhs => rw [hM]
    ext i j
    rw [Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_diagonal, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    by_cases h : s k = 0
    · simp [h]
    · simp only [h, ite_false]
      ring

/-! ### Hermitian matrices -/

/-- The trace norm of a Hermitian matrix is the sum of the moduli of its eigenvalues. -/
theorem traceNorm_hermitian {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    traceNorm H = ∑ i, |hH.eigenvalues i| := by
  have hU := hH.eigenvectorUnitary.2
  have hU' : (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ ∈ unitaryGroup n ℂ := Unitary.star_mem hU
  conv_lhs => rw [hermitian_eq_mul hH]
  rw [traceNorm_mul_unitary hU', traceNorm_unitary_mul hU, traceNorm_diagonal]
  exact Finset.sum_congr rfl fun i _ => Complex.norm_real _

/-- The trace norm of a positive semidefinite matrix is its trace. -/
theorem traceNorm_posSemidef {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    traceNorm M = M.trace.re := by
  rw [traceNorm_hermitian hM.1, re_trace_eq_sum_eigenvalues hM.1]
  exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (hM.eigenvalues_nonneg i)

/-- The negative part of a Hermitian matrix, attained by the projector on its negative
eigenspace. -/
theorem exists_effect {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ∃ P : Matrix n n ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
      (P * H).trace.re = -((traceNorm H - H.trace.re) / 2) := by
  obtain ⟨U, hU⟩ : ∃ U : Matrix n n ℂ, U = hH.eigenvectorUnitary := ⟨_, rfl⟩
  have hUu : U ∈ unitaryGroup n ℂ := hU ▸ hH.eigenvectorUnitary.2
  have hUU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hUu
  have hUU' : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hUu
  let d : n → ℂ := fun i => if hH.eigenvalues i < 0 then 1 else 0
  refine ⟨U * diagonal d * Uᴴ, ?_, ?_, ?_⟩
  · refine PosSemidef.mul_mul_conjTranspose_same (posSemidef_diagonal_iff.2 fun i => ?_) U
    simp only [d]
    split_ifs <;> simp
  · have h : 1 - U * diagonal d * Uᴴ = U * diagonal (fun i => 1 - d i) * Uᴴ := by
      rw [← diagonal_sub, diagonal_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU']
    rw [h]
    refine PosSemidef.mul_mul_conjTranspose_same (posSemidef_diagonal_iff.2 fun i => ?_) U
    simp only [d]
    split_ifs <;> simp
  · have h : (U * diagonal d * Uᴴ * H).trace =
        (diagonal d * diagonal (fun i => (hH.eigenvalues i : ℂ))).trace := by
      conv_lhs => rw [hermitian_eq_mul hH, ← hU]
      rw [← Matrix.mul_assoc, trace_mul_comm]
      simp only [← Matrix.mul_assoc]
      rw [hUU, Matrix.one_mul, Matrix.mul_assoc (diagonal d), hUU, Matrix.mul_one]
    rw [h, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum, traceNorm_hermitian hH,
      re_trace_eq_sum_eigenvalues hH, ← Finset.sum_sub_distrib, Finset.sum_div,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [d]
    split_ifs with hi
    · rw [one_mul, Complex.ofReal_re, abs_of_neg hi]
      ring
    · rw [zero_mul, Complex.zero_re, abs_of_nonneg (not_lt.1 hi)]
      ring

-- The hypothesis `hH` belongs to the fixed interface; the bound holds for every square matrix.
set_option linter.unusedVariables false in
/-- No effect `0 ≤ P ≤ 1` does better. -/
theorem neg_le_effect {H P : Matrix n n ℂ} (hH : H.IsHermitian) (hP : P.PosSemidef)
    (hP1 : (1 - P).PosSemidef) : -((traceNorm H - H.trace.re) / 2) ≤ (P * H).trace.re := by
  have hPP : Pᴴ = P := hP.1
  have hW : IsContraction (1 - (2 : ℂ) • P) := by
    have h : 1 - (1 - (2 : ℂ) • P)ᴴ * (1 - (2 : ℂ) • P) =
        (4 : ℂ) • (Pᴴ * (1 - P) * P + (1 - P)ᴴ * P * (1 - P)) := by
      rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_sub, conjTranspose_one, hPP]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_assoc, star_ofNat]
      module
    unfold IsContraction
    rw [h]
    exact ((hP1.conjTranspose_mul_mul_same P).add (hP.conjTranspose_mul_mul_same (1 - P))).smul
      (by norm_num)
  have h := (Complex.re_le_norm _).trans (norm_trace_mul_le hW H)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, trace_sub, trace_smul, Complex.sub_re,
    smul_eq_mul, Complex.mul_re] at h
  norm_num at h
  linarith

end E32
