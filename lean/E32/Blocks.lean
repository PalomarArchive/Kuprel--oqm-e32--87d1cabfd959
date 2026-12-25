module

public import E32.Defs

/-!
# OQM E32: block bounds for effects and the core inequality

Write the vector on `A × B × C` as a family of matrices `F i : Matrix B C ℂ`, one for each basis
vector `i` of `A`. The blocks `P_ij` of an operator on `A × B` act on such matrices from the left,
and the blocks `Q_ij` of an operator on `A × C` act from the right by `F ↦ F * Q_ijᵀ`, so the two
actions commute because matrix multiplication is associative.

For effects `0 ≤ P ≤ 1`, `0 ≤ Q ≤ 1` and weights `p, q ≥ 0` with `p² + q² ≤ 1` we prove
(`core_inequality`), with `s_i = ‖F i‖` the Hilbert-Schmidt norm,
`0 ≤ ½ ∑_{i ≠ j} s_i s_j + p ∑_{i,j} Re⟨F_j, P_ij F_i⟩ + q ∑_{i,j} Re⟨F_j, F_i Q_ijᵀ⟩`.
The proof is the row dominance argument of Lyu (arXiv:2611.40361), written without dividing by the
norms `s_i`.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace E32

section HilbertSchmidt

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The real part of the Hilbert-Schmidt inner product `Tr(Fᴴ G)`. -/
def ip (F G : Matrix m n ℂ) : ℝ := (Fᴴ * G).trace.re

/-- The inner product is symmetric. -/
theorem ip_comm (F G : Matrix m n ℂ) : ip F G = ip G F := by
  have h : (Fᴴ * G)ᴴ = Gᴴ * F := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [ip, ip, ← h, trace_conjTranspose]
  simp

/-- `⟨F, F⟩ ≥ 0`. -/
theorem ip_self_nonneg (F : Matrix m n ℂ) : 0 ≤ ip F F :=
  (Complex.le_def.1 (posSemidef_conjTranspose_mul_self F).trace_nonneg).1

/-- Additivity in the second argument. -/
theorem ip_add_right (F G H : Matrix m n ℂ) : ip F (G + H) = ip F G + ip F H := by
  simp [ip, Matrix.mul_add]

/-- Additivity in the first argument. -/
theorem ip_add_left (F G H : Matrix m n ℂ) : ip (F + G) H = ip F H + ip G H := by
  simp [ip, Matrix.add_mul]

/-- Real homogeneity in the second argument. -/
theorem ip_smul_right (r : ℝ) (F G : Matrix m n ℂ) : ip F (r • G) = r * ip F G := by
  simp [ip]

/-- Real homogeneity in the first argument. -/
theorem ip_smul_left (r : ℝ) (F G : Matrix m n ℂ) : ip (r • F) G = r * ip F G := by
  rw [ip_comm, ip_smul_right, ip_comm]

/-- Transposing both arguments does not change the inner product. -/
theorem ip_transpose (F G : Matrix m n ℂ) : ip Fᵀ Gᵀ = ip F G := by
  rw [ip, ip, trace_mul_comm Fᴴ G, ← trace_transpose (G * Fᴴ), transpose_mul]
  rfl

/-- `⟨F, F⟩` is the sum of the squared moduli of the entries. -/
theorem ip_self_eq_sum (F : Matrix m n ℂ) : ip F F = ∑ i, ∑ j, ‖F i j‖ ^ 2 := by
  rw [Finset.sum_comm]
  simp [ip, Matrix.trace, Matrix.mul_apply, Complex.conj_mul', ← Complex.ofReal_pow]

/-- The square of a linear combination. -/
theorem ip_self_comb (p q : ℝ) (F G : Matrix m n ℂ) :
    ip (p • F + q • G) (p • F + q • G) =
      p ^ 2 * ip F F + q ^ 2 * ip G G + 2 * (p * q) * ip F G := by
  rw [ip_add_left, ip_add_right, ip_add_right]
  simp only [ip_smul_left, ip_smul_right]
  rw [ip_comm G F]
  ring

/-- Cauchy-Schwarz. -/
theorem ip_sq_le (F G : Matrix m n ℂ) : ip F G ^ 2 ≤ ip F F * ip G G := by
  have h : ∀ t : ℝ, 0 ≤ ip G G * (t * t) + 2 * ip F G * t + ip F F := by
    intro t
    have h1 := ip_self_nonneg ((1 : ℝ) • F + t • G)
    rw [ip_self_comb] at h1
    linarith
  have h2 := discrim_le_zero h
  rw [discrim] at h2
  linarith

/-- The arithmetic-geometric mean bound `2⟨F, G⟩ ≤ ⟨F, F⟩ + ⟨G, G⟩`. -/
theorem two_mul_ip_le (F G : Matrix m n ℂ) : 2 * ip F G ≤ ip F F + ip G G := by
  have h1 := ip_self_nonneg ((1 : ℝ) • F + (-1 : ℝ) • G)
  rw [ip_self_comb] at h1
  linarith

end HilbertSchmidt

section Blocks

variable {A B C : Type*}

/-- The block `P_ij` of a matrix on `A × B`: the matrix `(b, b') ↦ P (i, b) (j, b')` on `B`. -/
def blk (P : Matrix (A × B) (A × B) ℂ) (i j : A) : Matrix B B ℂ :=
  P.submatrix (Prod.mk i) (Prod.mk j)

/-- For Hermitian `P`, the adjoint of the block `P_ij` is `P_ji`. -/
theorem blk_conjTranspose {P : Matrix (A × B) (A × B) ℂ} (hP : P.IsHermitian) (i j : A) :
    (blk P i j)ᴴ = blk P j i := by
  rw [blk, conjTranspose_submatrix, hP.eq, blk]

/-- `P - P²` is positive semidefinite for an effect `0 ≤ P ≤ 1`. -/
theorem posSemidef_sub_mul_self {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ}
    (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef) : (P - P * P).PosSemidef := by
  have h1 := hP1.conjTranspose_mul_mul_same P
  have h2 := hP.conjTranspose_mul_mul_same (1 - P)
  rw [hP.isHermitian.eq] at h1
  rw [hP1.isHermitian.eq] at h2
  have h : P - P * P = P * (1 - P) * P + (1 - P) * P * (1 - P) := by noncomm_ring
  rw [h]
  exact h1.add h2

variable [Fintype A] [Fintype B] [Fintype C]

/-- The inner product on `A × B` is the sum of the inner products of the row blocks. -/
theorem ip_eq_sum_rows (G H : Matrix (A × B) C ℂ) :
    ip G H = ∑ k, ip (G.submatrix (Prod.mk k) id) (H.submatrix (Prod.mk k) id) := by
  simp only [ip, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, submatrix_apply,
    id_eq, Fintype.sum_prod_type, ← Complex.re_sum]
  rw [Finset.sum_comm]

variable [DecidableEq A] [DecidableEq B]

/-- The matrix with `F` in row block `l` and zeros elsewhere. -/
def emb (l : A) (F : Matrix B C ℂ) : Matrix (A × B) C ℂ :=
  Matrix.of fun x c => if x.1 = l then F x.2 c else 0

omit [Fintype A] [Fintype B] [Fintype C] [DecidableEq B] in
/-- The row blocks of `emb l F`. -/
theorem emb_row (l k : A) (F : Matrix B C ℂ) :
    (emb l F).submatrix (Prod.mk k) id = if k = l then F else 0 := by
  ext b c
  by_cases h : k = l <;> simp [emb, h]

omit [Fintype C] [DecidableEq B] in
/-- The row block `k` of `P (emb l F)` is `P_kl F`. -/
theorem mul_emb_row (P : Matrix (A × B) (A × B) ℂ) (l k : A) (F : Matrix B C ℂ) :
    (P * emb l F).submatrix (Prod.mk k) id = blk P k l * F := by
  ext b c
  simp [Matrix.mul_apply, emb, blk, Fintype.sum_prod_type]

/-- **Block bound**: for an effect `P`, `∑_k ‖P_kl F‖² ≤ Re⟨F, P_ll F⟩`. -/
theorem sum_blk_le {P : Matrix (A × B) (A × B) ℂ} (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef)
    (l : A) (F : Matrix B C ℂ) :
    ∑ k, ip (blk P k l * F) (blk P k l * F) ≤ ip F (blk P l l * F) := by
  have h1 : ip (P * emb l F) (P * emb l F) = ∑ k, ip (blk P k l * F) (blk P k l * F) := by
    rw [ip_eq_sum_rows]
    simp only [mul_emb_row]
  have h2 : ip (emb l F) (P * emb l F) = ip F (blk P l l * F) := by
    rw [ip_eq_sum_rows, Finset.sum_eq_single l]
    · rw [mul_emb_row, emb_row, ite_eq_left rfl]
    · intro k _ hk
      rw [emb_row, ite_eq_right hk]
      simp [ip]
    · simp
  have h3 := ((posSemidef_sub_mul_self hP hP1).conjTranspose_mul_mul_same (emb l F)).trace_nonneg
  have h4 : (emb l F)ᴴ * (P - P * P) * emb l F =
      (emb l F)ᴴ * (P * emb l F) - (P * emb l F)ᴴ * (P * emb l F) := by
    rw [conjTranspose_mul, hP.isHermitian.eq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [h4, trace_sub] at h3
  have h5 := (Complex.le_def.1 h3).1
  rw [Complex.sub_re, Complex.zero_re] at h5
  rw [← h1, ← h2]
  exact sub_nonneg.1 h5

/-- The block bound without the diagonal term. -/
theorem sum_erase_blk_le {P : Matrix (A × B) (A × B) ℂ} (hP : P.PosSemidef)
    (hP1 : (1 - P).PosSemidef) (l : A) (F : Matrix B C ℂ) :
    ∑ k ∈ Finset.univ.erase l, ip (blk P k l * F) (blk P k l * F) ≤ ip F (blk P l l * F) := by
  refine le_trans ?_ (sum_blk_le hP hP1 l F)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    fun k _ _ => ip_self_nonneg _

/-- Off-diagonal blocks of an effect have norm at most one half: `‖P_kl F‖² ≤ ‖F‖² / 4`. -/
theorem blk_le_quarter {P : Matrix (A × B) (A × B) ℂ} (hP : P.PosSemidef)
    (hP1 : (1 - P).PosSemidef) {k l : A} (hkl : k ≠ l) (F : Matrix B C ℂ) :
    ip (blk P k l * F) (blk P k l * F) ≤ ip F F / 4 := by
  have h1 := sum_blk_le hP hP1 l F
  have h2 : ∑ k' ∈ {k, l}, ip (blk P k' l * F) (blk P k' l * F) ≤
      ∑ k', ip (blk P k' l * F) (blk P k' l * F) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => ip_self_nonneg _
  rw [Finset.sum_pair hkl] at h2
  have h3 := ip_self_nonneg ((1 / 2 : ℝ) • F + (-1 : ℝ) • (blk P l l * F))
  rw [ip_self_comb] at h3
  linarith

end Blocks

section RightAction

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

omit [Fintype A] in
/-- The adjoint relation `⟨G, P_ij F⟩ = ⟨P_ji G, F⟩` for Hermitian `P`. -/
theorem ip_blk_symm {P : Matrix (A × B) (A × B) ℂ} (hP : P.IsHermitian) (i j : A)
    (F G : Matrix B C ℂ) : ip G (blk P i j * F) = ip F (blk P j i * G) := by
  rw [ip_comm, ip, conjTranspose_mul, blk_conjTranspose hP, Matrix.mul_assoc, ip]

omit [Fintype A] [Fintype B] in
/-- The right action of a block is the left action on the transpose. -/
theorem blk_mul_transpose (Q : Matrix (A × C) (A × C) ℂ) (i j : A) (F : Matrix B C ℂ) :
    blk Q i j * Fᵀ = (F * (blk Q i j)ᵀ)ᵀ := by
  rw [transpose_mul, transpose_transpose]

omit [Fintype A] in
/-- The adjoint relation for the right action of a Hermitian `Q`. -/
theorem ip_blk_right_symm {Q : Matrix (A × C) (A × C) ℂ} (hQ : Q.IsHermitian) (i j : A)
    (F G : Matrix B C ℂ) : ip G (F * (blk Q i j)ᵀ) = ip F (G * (blk Q j i)ᵀ) := by
  have h := ip_blk_symm hQ i j Fᵀ Gᵀ
  rwa [blk_mul_transpose, blk_mul_transpose, ip_transpose, ip_transpose] at h

omit [Fintype A] in
/-- The two actions commute, so the cross term can be moved to the adjoint blocks. -/
theorem ip_cross {P : Matrix (A × B) (A × B) ℂ} {Q : Matrix (A × C) (A × C) ℂ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (i j : A) (F : Matrix B C ℂ) :
    ip (blk P i j * F) (F * (blk Q i j)ᵀ) = ip (F * (blk Q j i)ᵀ) (blk P j i * F) := by
  have h : ((blk Q j i)ᵀ)ᴴ = (blk Q i j)ᵀ := by
    rw [← blk_conjTranspose hQ j i]
    rfl
  rw [ip, ip, conjTranspose_mul, conjTranspose_mul, blk_conjTranspose hP, h, Matrix.mul_assoc,
    Matrix.mul_assoc, trace_mul_comm (blk Q i j)ᵀ, Matrix.mul_assoc, Matrix.mul_assoc]

variable [DecidableEq A] [DecidableEq C]

/-- The block bound for the right action of an effect `Q`. -/
theorem sum_erase_blk_right_le {Q : Matrix (A × C) (A × C) ℂ} (hQ : Q.PosSemidef)
    (hQ1 : (1 - Q).PosSemidef) (l : A) (F : Matrix B C ℂ) :
    ∑ k ∈ Finset.univ.erase l, ip (F * (blk Q k l)ᵀ) (F * (blk Q k l)ᵀ) ≤
      ip F (F * (blk Q l l)ᵀ) := by
  have h := sum_erase_blk_le hQ hQ1 l Fᵀ
  simpa only [blk_mul_transpose, ip_transpose] using h

/-- Off-diagonal blocks of an effect act on the right with norm at most one half. -/
theorem blk_right_le_quarter {Q : Matrix (A × C) (A × C) ℂ} (hQ : Q.PosSemidef)
    (hQ1 : (1 - Q).PosSemidef) {k l : A} (hkl : k ≠ l) (F : Matrix B C ℂ) :
    ip (F * (blk Q k l)ᵀ) (F * (blk Q k l)ᵀ) ≤ ip F F / 4 := by
  have h := blk_le_quarter hQ hQ1 hkl Fᵀ
  simpa only [blk_mul_transpose, ip_transpose] using h

variable [DecidableEq B]

/-- **Row bound**: with `Z_ij F = p P_ij F + q F Q_ijᵀ` and `i ≠ j`, one has
`‖Z_ij F‖² ≤ ‖F‖² / 4 + p q (‖P_ji F‖² + ‖F Q_jiᵀ‖²)`. -/
theorem row_bound {P : Matrix (A × B) (A × B) ℂ} {Q : Matrix (A × C) (A × C) ℂ}
    (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef) (hQ : Q.PosSemidef) (hQ1 : (1 - Q).PosSemidef)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ^ 2 + q ^ 2 ≤ 1) {i j : A} (hij : i ≠ j)
    (F : Matrix B C ℂ) :
    ip (p • (blk P i j * F) + q • (F * (blk Q i j)ᵀ))
        (p • (blk P i j * F) + q • (F * (blk Q i j)ᵀ)) ≤
      ip F F / 4 + p * q * (ip (blk P j i * F) (blk P j i * F) +
        ip (F * (blk Q j i)ᵀ) (F * (blk Q j i)ᵀ)) := by
  rw [ip_self_comb, ip_cross hP.isHermitian hQ.isHermitian]
  have h1 := mul_le_mul_of_nonneg_left (blk_le_quarter hP hP1 hij F) (sq_nonneg p)
  have h2 := mul_le_mul_of_nonneg_left (blk_right_le_quarter hQ hQ1 hij F) (sq_nonneg q)
  have h3 := mul_le_mul_of_nonneg_left (two_mul_ip_le (F * (blk Q j i)ᵀ) (blk P j i * F))
    (mul_nonneg hp hq)
  have h4 := mul_le_mul_of_nonneg_right hpq (ip_self_nonneg F)
  linarith

end RightAction

section Copositivity

/-- The bound for one off-diagonal entry, from the two Cauchy-Schwarz bounds of row `i` and row `j`.
-/
theorem pair_bound {x a b s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : x ^ 2 ≤ t ^ 2 * (s ^ 2 / 4 + a)) (h2 : x ^ 2 ≤ s ^ 2 * (t ^ 2 / 4 + b)) :
    -((a + b) / 2) ≤ x + s * t / 2 := by
  have h3 : x ^ 2 - (s * t) ^ 2 / 4 ≤ s * t * (a + b) / 2 := by
    by_contra h
    have h := not_le.1 h
    have h4 : 0 ≤ s * t * (a + b) / 2 := by positivity
    have h5 : (x ^ 2 - (s * t) ^ 2 / 4) ^ 2 ≤ (t ^ 2 * a) * (s ^ 2 * b) := by
      rw [sq]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    have h6 := pow_lt_pow_left₀ h h4 two_ne_zero
    have h7 := sq_nonneg (s * t * (a - b))
    nlinarith
  have h8 := abs_le_of_sq_le_sq' (a := x) (b := s * t / 2 + (a + b) / 2)
    (by nlinarith [sq_nonneg (a + b)]) (by positivity)
  linarith [h8.1]

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Row dominance implies that the quadratic form is nonnegative. -/
theorem nonneg_of_row_dominance {T β : A → A → ℝ} {s : A → ℝ}
    (hoff : ∀ i j, i ≠ j → -((β i j + β j i) / 2) ≤ T i j + s i * s j / 2)
    (hdiag : ∀ i, ∑ j ∈ Finset.univ.erase i, β i j ≤ T i i) :
    0 ≤ ((∑ i, s i) ^ 2 - ∑ i, s i ^ 2) / 2 + ∑ i, ∑ j, T i j := by
  have e1 : (∑ i, s i) ^ 2 = ∑ i, (s i ^ 2 + ∑ j ∈ Finset.univ.erase i, s i * s j) := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
  have e2 : ∑ i, ∑ j, T i j = ∑ i, (T i i + ∑ j ∈ Finset.univ.erase i, T i j) :=
    Finset.sum_congr rfl fun i _ => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have e3 : ∑ i, ∑ j ∈ Finset.univ.erase i, β j i = ∑ i, ∑ j ∈ Finset.univ.erase i, β i j :=
    Finset.sum_comm' (by simp [ne_comm])
  have h1 : ∑ i, ∑ j ∈ Finset.univ.erase i, (-((β i j + β j i) / 2)) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, (T i j + s i * s j / 2) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
      hoff i j (Finset.ne_of_mem_erase hj).symm
  have h2 : ∑ i, ∑ j ∈ Finset.univ.erase i, β i j ≤ ∑ i, T i i :=
    Finset.sum_le_sum fun i _ => hdiag i
  rw [e1, e2]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div] at *
  linarith

end Copositivity

section Core

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- **The core inequality**, which takes the place of Lyu's copositivity of his matrix `M`: it is
stated for the rows `F i` themselves, and taking `F i = t_i w_i` with unit vectors `w_i` and
`t_i ≥ 0` gives `tᵀ M t ≥ 0`. For effects `P` on `A × B` and `Q` on `A × C`, weights `p, q ≥ 0`
with `p² + q² ≤ 1`, and matrices `F i` of Hilbert-Schmidt norm `s i`,
`0 ≤ ½ ∑_{i ≠ j} s_i s_j + p ∑_{i,j} Re⟨F_j, P_ij F_i⟩ + q ∑_{i,j} Re⟨F_j, F_i Q_ijᵀ⟩`. -/
theorem core_inequality {P : Matrix (A × B) (A × B) ℂ} {Q : Matrix (A × C) (A × C) ℂ}
    (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef) (hQ : Q.PosSemidef) (hQ1 : (1 - Q).PosSemidef)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ^ 2 + q ^ 2 ≤ 1)
    (F : A → Matrix B C ℂ) (s : A → ℝ) (hs : ∀ i, 0 ≤ s i) (hF : ∀ i, ip (F i) (F i) = s i ^ 2) :
    0 ≤ ((∑ i, s i) ^ 2 - ∑ i, s i ^ 2) / 2 +
      (p * ∑ i, ∑ j, ip (F j) (blk P i j * F i) +
        q * ∑ i, ∑ j, ip (F j) (F i * (blk Q i j)ᵀ)) := by
  let T : A → A → ℝ := fun i j => ip (F j) (p • (blk P i j * F i) + q • (F i * (blk Q i j)ᵀ))
  let β : A → A → ℝ := fun i j => p * q * (ip (blk P j i * F i) (blk P j i * F i) +
    ip (F i * (blk Q j i)ᵀ) (F i * (blk Q j i)ᵀ))
  have hT : ∀ i j, T i j = p * ip (F j) (blk P i j * F i) + q * ip (F j) (F i * (blk Q i j)ᵀ) :=
    fun i j => by simp only [T, ip_add_right, ip_smul_right]
  have hsymm : ∀ i j, T i j = T j i := fun i j => by
    rw [hT, hT, ip_blk_symm hP.isHermitian, ip_blk_right_symm hQ.isHermitian]
  have hβ : ∀ i j, 0 ≤ β i j := fun i j =>
    mul_nonneg (mul_nonneg hp hq) (add_nonneg (ip_self_nonneg _) (ip_self_nonneg _))
  have hsq : ∀ i j, i ≠ j → T i j ^ 2 ≤ s j ^ 2 * (s i ^ 2 / 4 + β i j) := fun i j hij => by
    refine (ip_sq_le _ _).trans ?_
    have h := row_bound hP hP1 hQ hQ1 hp hq hpq hij (F i)
    rw [hF i] at h
    rw [hF j]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hsum : ∑ i, ∑ j, T i j = p * ∑ i, ∑ j, ip (F j) (blk P i j * F i) +
      q * ∑ i, ∑ j, ip (F j) (F i * (blk Q i j)ᵀ) := by
    simp only [hT, Finset.sum_add_distrib, Finset.mul_sum]
  rw [← hsum]
  refine nonneg_of_row_dominance (β := β) (fun i j hij => ?_) fun i => ?_
  · refine pair_bound (hs i) (hs j) (hβ i j) (hβ j i) (hsq i j hij) ?_
    rw [hsymm i j]
    exact hsq j i hij.symm
  · have h1 := sum_erase_blk_le hP hP1 i (F i)
    have h2 := sum_erase_blk_right_le hQ hQ1 i (F i)
    have h3 : 0 ≤ ip (F i) (blk P i i * F i) :=
      le_trans (Finset.sum_nonneg fun _ _ => ip_self_nonneg _) h1
    have h4 : 0 ≤ ip (F i) (F i * (blk Q i i)ᵀ) :=
      le_trans (Finset.sum_nonneg fun _ _ => ip_self_nonneg _) h2
    have hp1 : p ≤ 1 := by nlinarith [sq_nonneg q]
    have hq1 : q ≤ 1 := by nlinarith [sq_nonneg p]
    have h5 : p * q ≤ p := mul_le_of_le_one_right hp hq1
    have h6 : p * q ≤ q := mul_le_of_le_one_left hq hp1
    calc ∑ j ∈ Finset.univ.erase i, β i j
        = p * q * (∑ j ∈ Finset.univ.erase i, ip (blk P j i * F i) (blk P j i * F i) +
            ∑ j ∈ Finset.univ.erase i, ip (F i * (blk Q j i)ᵀ) (F i * (blk Q j i)ᵀ)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ p * q * (ip (F i) (blk P i i * F i) + ip (F i) (F i * (blk Q i i)ᵀ)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_nonneg hp hq)
      _ ≤ T i i := by
          rw [hT, mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right h5 h3) (mul_le_mul_of_nonneg_right h6 h4)

end Core

end E32
