/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Matrix bounds for trace sampling

The two matrix norms used below are the Frobenius and Euclidean operator norms.
See Martinsson and Tropp, *Randomized numerical linear algebra: foundations and algorithms*,
§§2.6 and 4.2.
-/

@[expose] public section

noncomputable section

namespace Matrix
variable {m : Type*} [Fintype m] [DecidableEq m]

open scoped Matrix.Norms.Frobenius in
/-- **Squared Frobenius norm.** For a real square matrix `A` on a finite index type,
`‖A‖_F² = ∑ i, ∑ j, A i j ^ 2`, where `‖·‖_F` is the Frobenius norm.

Source: derived here. -/
theorem frobenius_norm_sq_eq_sum_sq (A : Matrix m m ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs]

open scoped Matrix.Norms.L2Operator

private theorem norm_eq_eigenvalues {A : Matrix m m ℝ} (h : A.IsHermitian) :
    ‖A‖ = ‖h.eigenvalues‖ := by
  conv_lhs => rw [h.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  rfl

private theorem trace_sq_spectral {A : Matrix m m ℝ} (h : A.IsHermitian) :
    (A * A).trace = ∑ i, h.eigenvalues i ^ 2 := by
  let U := h.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℝ _ U
  have hd : A = C (diagonal h.eigenvalues) := h.spectral_theorem
  calc
    (A * A).trace = (C (diagonal h.eigenvalues * diagonal h.eigenvalues)).trace := by
      rw [map_mul, ← hd]
    _ = _ := by
      simp only [C, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
        one_mul, diagonal_mul_diagonal, trace_diagonal, sq]

omit [DecidableEq m] in
/-- **Trace of the square of a symmetric matrix.** For a real symmetric matrix `A` on a
finite index type, `tr (A * A) = ∑ i, ∑ j, A i j ^ 2`.

Source: derived here. -/
theorem IsSymm.trace_mul_self_eq_sum_sq {A : Matrix m m ℝ} (h : A.IsSymm) :
    (A * A).trace = ∑ i, ∑ j, A i j ^ 2 := by
  change (∑ i, ∑ j, A i j * A j i) = _
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h.apply i j, sq]

omit [DecidableEq m] in
/-- **Positive sum of diagonal squares.** If `A` is a nonzero real positive semidefinite
matrix on a finite index type, then `0 < ∑ i, A i i ^ 2`.

Source: derived here. -/
theorem PosSemidef.sum_sq_diag_pos {A : Matrix m m ℝ} (h : A.PosSemidef) (hne : A ≠ 0) :
    0 < ∑ i, A i i ^ 2 := by
  apply lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro hz
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (A i i))).1 hz.symm
  apply hne <| h.trace_eq_zero_iff.mp ?_
  exact Finset.sum_eq_zero fun i hi => by simpa using hall i hi

private theorem PosSemidef.eigenvalue_le_l2_opNorm {A : Matrix m m ℝ} (h : A.PosSemidef)
    (i : m) : h.1.eigenvalues i ≤ ‖A‖ := by
  rw [norm_eq_eigenvalues h.1]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (h.eigenvalues_nonneg i)] using
    norm_le_pi_norm h.1.eigenvalues i

/-- **Euclidean operator norm bounded by the trace.** For a real positive semidefinite matrix
`A` on a finite index type, `‖A‖₂ ≤ tr A`, where `‖·‖₂` is the Euclidean operator norm.

Source: Martinsson and Tropp, §2.6; the inequality including the zero matrix is derived here. -/
theorem PosSemidef.l2_opNorm_le_trace {A : Matrix m m ℝ} (h : A.PosSemidef) :
    ‖A‖ ≤ A.trace := by
  rw [norm_eq_eigenvalues h.1, h.1.trace_eq_sum_eigenvalues]
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => h.eigenvalues_nonneg i)).2
  intro i
  simpa only [Real.norm_eq_abs, abs_of_nonneg (h.eigenvalues_nonneg i)] using
    Finset.single_le_sum (f := h.1.eigenvalues) (fun j _ => h.eigenvalues_nonneg j)
      (Finset.mem_univ i)

/-- **Trace bounded by rank times Euclidean operator norm.** For a finite real positive
semidefinite matrix `A`, `tr A ≤ rank A * ‖A‖₂`, with `‖·‖₂` the Euclidean operator norm.

Source: Martinsson and Tropp, §2.6; the inequality including the zero matrix is derived here. -/
theorem PosSemidef.trace_le_rank_mul_l2_opNorm {A : Matrix m m ℝ} (h : A.PosSemidef) :
    A.trace ≤ A.rank * ‖A‖ := by
  classical
  let e := h.1.eigenvalues
  rw [h.1.trace_eq_sum_eigenvalues, h.1.rank_eq_card_non_zero_eigs]
  calc
    ∑ i, e i = ∑ i ∈ Finset.univ.filter (fun i => e i ≠ 0), e i := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by split <;> simp_all
    _ = ∑ i : {i // e i ≠ 0}, e i := Finset.sum_subtype _ (by simp) _
    _ ≤ ∑ _i : {i // e i ≠ 0}, ‖A‖ := Finset.sum_le_sum fun i _ => h.eigenvalue_le_l2_opNorm i
    _ = _ := by simp [e]

/-- **Trace of the square bounded by Euclidean operator norm times trace.** For a finite
real positive semidefinite matrix `A`, `tr (A * A) ≤ ‖A‖₂ * tr A`, with `‖·‖₂` the Euclidean
operator norm.

Source: derived here from the nonnegative eigenvalues. -/
theorem PosSemidef.trace_mul_self_le_l2_opNorm_mul_trace {A : Matrix m m ℝ} (h : A.PosSemidef) :
    (A * A).trace ≤ ‖A‖ * A.trace := by
  have ht : A.trace = ∑ i, h.1.eigenvalues i := h.1.trace_eq_sum_eigenvalues
  rw [trace_sq_spectral h.1, ht, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [sq] using mul_le_mul_of_nonneg_right (h.eigenvalue_le_l2_opNorm i)
    (h.eigenvalues_nonneg i)

end Matrix
