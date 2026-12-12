/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
import MathlibExt.LinearAlgebra.Matrix.DiagonalDominance
import Mathlib.Analysis.Matrix.Order

/-!
# Diagonal Lyapunov certificates for Metzler matrices

Write $v=(-A)^{-1}\mathbf1$ and $w=(-A^T)^{-1}\mathbf1$. For a Hurwitz Metzler matrix, both
are strictly positive, even when the off-diagonal support is reducible. The certificate has
diagonal $w_i/v_i$. For the converse, split a complex eigenvector into real and imaginary parts.
-/

namespace Matrix
namespace MetzlerLyapunov

private abbrev M (ι : Type*) := Matrix ι ι ℝ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma resolvent_ones (A : M ι) (met : ∀ i j, i ≠ j → 0 ≤ A i j) (h : A.IsHurwitz) :
    let v := (-A)⁻¹ *ᵥ (1 : ι → ℝ)
    (∀ i, 0 < v i) ∧ A *ᵥ v = -(1 : ι → ℝ) := by
  have m : (-A).IsNonsingularMMatrix := ⟨fun i j n ↦ neg_nonpos.mpr (met i j n), by simpa using h⟩
  have unit := (isUnit_iff_isUnit_det _).mp m.isUnit
  let v := (-A)⁻¹ *ᵥ (1 : ι → ℝ)
  have solve : (-A) *ᵥ v = 1 := by dsimp [v]; rw [mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]
  refine ⟨fun i ↦ ?_, by simpa only [neg_mulVec, neg_eq_iff_eq_neg] using solve⟩
  change 0 < ∑ j, (-A)⁻¹ i j * 1
  simp only [mul_one]; by_contra! bad
  have nonneg (j) := m.inv_nonneg i j
  have sum := le_antisymm bad (Finset.sum_nonneg fun j _ ↦ nonneg j)
  have row (j) : (-A)⁻¹ i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ nonneg j)).mp sum j (Finset.mem_univ _)
  have e := congrFun (congrFun (nonsing_inv_mul (-A) unit) i) i
  simp [Matrix.mul_apply, row] at e

-- A positive test vector for a symmetric Z-matrix makes it positive definite if its image
-- is strictly positive. Scaling by the test vector gives strict row diagonal dominance.
omit [DecidableEq ι] in
private lemma pos_of_test (Q : M ι) (sym : Q.IsSymm) (z : Q.IsZMatrix) (v : ι → ℝ)
    (pos : ∀ i, 0 < v i) (test : ∀ i, 0 < (Q *ᵥ v) i) : Q.PosDef := by
  classical
  let H := diagonal v * Q * diagonal v
  have entry (i j) : H i j = v i * Q i j * v j := by simp [H, mul_diagonal, diagonal_mul]
  have hs : H.IsSymm := IsSymm.ext fun i j ↦ by rw [entry, entry, sym.apply i j]; ring
  have hz (i j) (ne : i ≠ j) : H i j ≤ 0 := by
    rw [entry]; exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (pos i).le (z _ _ ne)) (pos j).le
  let r (i) := ∑ j, H i j
  have rp (i) : 0 < r i := by
    have e : r i = v i * (Q *ᵥ v) i := by
      simp [r, entry, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [e]; exact mul_pos (pos _) (test _)
  have weak : (H - diagonal r).PosSemidef := by
    apply posSemidef_of_diagonallyDominant
      ((isHermitian_iff_isSymm.mpr hs).sub (isHermitian_diagonal r))
    intro i
    have off (j) : (if i = j then 0 else |(H - diagonal r) i j|) =
        (if j = i then 0 else -H i j) := by
      by_cases ne : i = j
      · subst j; simp
      · simp [ne, Ne.symm ne, abs_of_nonpos (hz i j ne)]
    rw [Finset.sum_congr rfl (fun j _ ↦ off j)]
    change _ ≤ H i i - diagonal r i i; rw [diagonal_apply_eq]
    have eq (j) : (if j = i then 0 else -H i j) = (if j = i then H i i else 0) - H i j := by
      by_cases h : j = i <;> simp [h]
    simp only [eq, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      r, le_refl]
  have hp : H.PosDef := by
    simpa only [sub_add_cancel] using PosDef.posSemidef_add weak (PosDef.diagonal rp)
  let D := diagonal (fun i ↦ (v i)⁻¹)
  have dv : D * diagonal v = 1 := by
    ext i j; by_cases e : i = j <;> simp [D, Matrix.one_apply, e, (pos _).ne']
  have vd : diagonal v * D = 1 := by
    ext i j; by_cases e : i = j <;> simp [D, Matrix.one_apply, e, (pos _).ne']
  have u : IsUnit D := (isUnit_iff_isUnit_det D).mpr (isUnit_det_of_right_inverse dv)
  have p := hp.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit u)
  have ds : Dᴴ = D := isHermitian_diagonal _
  rw [ds] at p
  change (D * (diagonal v * Q * diagonal v) * D).PosDef at p
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, dv, Matrix.one_mul, Matrix.mul_assoc, vd,
    Matrix.mul_one] at p

private lemma certificate (A : M ι) (met : ∀ i j, i ≠ j → 0 ≤ A i j) (h : A.IsHurwitz) :
    let v := (-A)⁻¹ *ᵥ (1 : ι → ℝ)
    let w := (-Aᵀ)⁻¹ *ᵥ (1 : ι → ℝ)
    let p := fun i ↦ w i / v i
    (∀ i, 0 < p i) ∧ (-(Aᵀ * diagonal p + diagonal p * A)).PosDef := by
  let v := (-A)⁻¹ *ᵥ (1 : ι → ℝ); let w := (-Aᵀ)⁻¹ *ᵥ (1 : ι → ℝ)
  let p (i) := w i / v i
  obtain ⟨hv, av⟩ := resolvent_ones A met h
  obtain ⟨hw, aw⟩ := resolvent_ones Aᵀ (fun i j n ↦ met j i n.symm) (isHurwitz_transpose_iff.mpr h)
  have pp (i) : 0 < p i := div_pos (hw _) (hv _)
  let P := diagonal p
  let Q := -(Aᵀ * P + P * A)
  have pv : P *ᵥ v = w := by
    ext i; rw [show P = diagonal p from rfl, mulVec_diagonal]; exact div_mul_cancel₀ _ (hv i).ne'
  have qs : Q.IsSymm := by change Qᵀ = Q; simp [Q, P, transpose_add, transpose_mul, add_comm]
  have qz : Q.IsZMatrix := by
    intro i j ne; change -(Aᵀ * P + P * A) i j ≤ 0
    simp only [P, neg_nonpos, Matrix.add_apply, mul_diagonal, transpose_apply, diagonal_mul]
    exact add_nonneg (mul_nonneg (met _ _ ne.symm) (pp _).le) (mul_nonneg (pp _).le (met _ _ ne))
  refine ⟨pp, pos_of_test Q qs qz v hv fun i ↦ ?_⟩
  dsimp only [Q]; rw [neg_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, pv, aw, av]
  simp [P, mulVec_diagonal]; linarith [pp i]

-- The converse does not need entrywise positivity: apply the two real quadratic forms to the
-- real and imaginary parts of a complex eigenvector of A.
private lemma converse (A : M ι) (p : ι → ℝ) (pos : ∀ i, 0 < p i)
    (hq : (-(Aᵀ * diagonal p + diagonal p * A)).PosDef) : A.IsHurwitz := by
  intro μ hm
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hm
  obtain ⟨f, hf, fn⟩ := hm.exists_hasEigenvector
  have eig : A.map (algebraMap ℝ ℂ) *ᵥ f = μ • f := by
    simpa [Module.End.mem_eigenspace_iff] using hf
  let x (i) := (f i).re; let y (i) := (f i).im
  have ax (i) : (A *ᵥ x) i = μ.re * x i - μ.im * y i := by
    have e := congrArg Complex.re (congrFun eig i)
    simpa [mulVec, dotProduct, x, y, Complex.mul_re] using e
  have ay (i) : (A *ᵥ y) i = μ.re * y i + μ.im * x i := by
    have e := congrArg Complex.im (congrFun eig i)
    simpa [mulVec, dotProduct, x, y, Complex.mul_im] using e
  have nz : x ≠ 0 ∨ y ≠ 0 := by
    contrapose! fn; funext i; apply Complex.ext
    · exact congrFun fn.1 i
    · exact congrFun fn.2 i
  let Q := -(Aᵀ * diagonal p + diagonal p * A)
  have q (z : ι → ℝ) : z ⬝ᵥ (Q *ᵥ z) = -2 * ∑ i, p i * z i * (A *ᵥ z) i := by
    dsimp only [Q]; rw [neg_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_neg, dotProduct_add,
      dotProduct_mulVec z Aᵀ, vecMul_transpose]
    simp only [dotProduct, mulVec_diagonal, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  have sumq : 0 < x ⬝ᵥ (Q *ᵥ x) + y ⬝ᵥ (Q *ᵥ y) := by
    rcases nz with n | n
    · exact add_pos_of_pos_of_nonneg (hq.dotProduct_mulVec_pos n)
        (hq.posSemidef.dotProduct_mulVec_nonneg y)
    · exact add_pos_of_nonneg_of_pos (hq.posSemidef.dotProduct_mulVec_nonneg x)
        (hq.dotProduct_mulVec_pos n)
  rw [q, q, ← mul_add, ← Finset.sum_add_distrib] at sumq
  let E := ∑ i, p i * (x i ^ 2 + y i ^ 2)
  have eq : (∑ i, (p i * x i * (A *ᵥ x) i + p i * y i * (A *ᵥ y) i)) = μ.re * E := by
    dsimp only [E]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [ax, ay]; ring
  rw [eq] at sumq
  have e : 0 ≤ E :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (pos i).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  by_contra! nonneg; linarith [mul_nonneg nonneg e]

end MetzlerLyapunov

/-- **Diagonal Lyapunov stability for Metzler matrices.** A finite real square matrix with
nonnegative off-diagonal entries is Hurwitz if and only if there is a positive diagonal matrix
$P$ for which $-(A^T P+PA)$ is positive definite. No irreducibility is required.

Source: O. Dalin, A. Ovseevich and M. Margaliot, *On special quadratic Lyapunov functions for
linear dynamical systems with an invariant cone*, IEEE Trans. Automat. Control 69 (2024), no. 9,
6435–6441, [DOI](https://doi.org/10.1109/TAC.2024.3383456), read in
[arXiv:2309.11255v1, §III.B, p. 3](https://arxiv.org/pdf/2309.11255v1#page=3) and Theorem 3 and
Remark 7, p. 4, for existence of a diagonal certificate. The converse and empty case are proved
here. -/
public theorem isHurwitz_iff_exists_diagonalLyapunov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (met : ∀ i j, i ≠ j → 0 ≤ A i j) : A.IsHurwitz ↔
      ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ (-(Aᵀ * diagonal p + diagonal p * A)).PosDef := by
  constructor
  · intro h; exact ⟨_, MetzlerLyapunov.certificate A met h⟩
  · rintro ⟨p, pos, h⟩; exact MetzlerLyapunov.converse A p pos h

/-- **An explicit diagonal Lyapunov certificate.** For a Hurwitz Metzler matrix let
$v=(-A)^{-1}\mathbf1$ and $w=(-A^T)^{-1}\mathbf1$. Then $P=\operatorname{diag}(w_i/v_i)$ is
positive diagonal and $-(A^T P+PA)$ is positive definite.

Source: O. Dalin, A. Ovseevich and M. Margaliot, *On special quadratic Lyapunov functions for
linear dynamical systems with an invariant cone*, IEEE Trans. Automat. Control 69 (2024), no. 9,
6435–6441, [DOI](https://doi.org/10.1109/TAC.2024.3383456), read in
[arXiv:2309.11255v1, Proposition 1, p. 3](https://arxiv.org/pdf/2309.11255v1#page=3) and
Remark 7, p. 4, for positive left/right test vectors and a diagonal certificate. The explicit
choice from the two inverses applied to the all-ones vector and the empty case are proved here. -/
public theorem IsHurwitz.resolvent_diagonalLyapunov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (h : A.IsHurwitz) (met : ∀ i j, i ≠ j → 0 ≤ A i j) :
    let v := (-A)⁻¹ *ᵥ (1 : ι → ℝ)
    let w := (-Aᵀ)⁻¹ *ᵥ (1 : ι → ℝ)
    let p := fun i ↦ w i / v i
    (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧ (∀ i, 0 < p i) ∧
      (-(Aᵀ * diagonal p + diagonal p * A)).PosDef :=
  ⟨(MetzlerLyapunov.resolvent_ones A met h).1,
    (MetzlerLyapunov.resolvent_ones Aᵀ (fun i j n ↦ met j i n.symm)
      (isHurwitz_transpose_iff.mpr h)).1,
    MetzlerLyapunov.certificate A met h⟩

end Matrix
