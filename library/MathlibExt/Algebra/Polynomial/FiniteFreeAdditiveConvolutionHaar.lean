/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.FiniteFreeAdditiveConvolutionSignedPermutation
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Expected characteristic polynomials and finite free additive convolution

The Haar expectation identity. This module also re-exports the signed-permutation formula.

## References

* Adam W. Marcus, Daniel A. Spielman, and Nikhil Srivastava, *Finite free convolutions of
  polynomials*, Probability Theory and Related Fields 182 (2022),
  [arXiv:1504.00350v2](https://arxiv.org/abs/1504.00350v2), Theorem 2.10 with Lemma 2.6 and
  Corollary 2.7.
-/

open MeasureTheory
open scoped BigOperators Matrix

namespace Polynomial

private def signedPermUnitary {d : ℕ} (s : (Fin d → Bool) × Equiv.Perm (Fin d)) :
    Matrix.unitaryGroup (Fin d) ℂ := by
  refine ⟨Matrix.diagonal (fun i ↦ if s.1 i then 1 else -1) * s.2.permMatrix ℂ, ?_⟩
  apply Submonoid.mul_mem
  · rw [Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
    intro i
    cases s.1 i <;> simp [Unitary.mem_iff]
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp

-- Every row has squared norm one, so all entries lie in the closed unit disk.
private lemma compactSpace_unitaryGroup (d : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin d) ℂ) := by
  change CompactSpace (↑(unitary (Matrix (Fin d) (Fin d) ℂ)) : Set (Matrix (Fin d) (Fin d) ℂ))
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary ?_
  intro M hM i j
  change M i j ∈ Metric.closedBall (0 : ℂ) 1
  rw [Metric.mem_closedBall, dist_zero_right]
  have hrow : (∑ l : Fin d, Complex.normSq (M i l)) = 1 := by
    have h := congrArg (fun N : Matrix (Fin d) (Fin d) ℂ ↦ (N i i).re)
      (Matrix.mem_unitaryGroup_iff.mp hM)
    simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re,
      Matrix.one_apply_eq, Complex.one_re] using h
  have hj : Complex.normSq (M i j) ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (fun l _ ↦ Complex.normSq_nonneg (M i l)) (Finset.mem_univ j)
  exact le_of_not_gt fun h ↦ (not_lt_of_ge hj) (Complex.one_lt_normSq_iff.mpr h)

private lemma continuous_charpolyCoeff {d : ℕ} (k : ℕ) :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M.charpoly.coeff k) := by
  by_cases hk : k ≤ d
  · have h (M : Matrix (Fin d) (Fin d) ℂ) : M.charpoly.coeff k =
        (-1 : ℂ) ^ (d - k) * ∑ s ∈ (Finset.univ : Finset (Fin d)).powersetCard (d - k),
          (M.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det := by
      simpa only [Fintype.card_fin, Nat.sub_sub_self hk] using
        M.charpoly_coeff_eq_sum_minors (d - k)
          (by simpa only [Fintype.card_fin] using Nat.sub_le d k)
    simp_rw [h]
    exact continuous_const.mul (continuous_finsetSum _ fun s _ ↦
      (continuous_id.matrix_submatrix (Subtype.val : s → Fin d) Subtype.val).matrix_det)
  · have h (M : Matrix (Fin d) (Fin d) ℂ) : M.charpoly.coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by simpa using Nat.lt_of_not_ge hk)
    simp_rw [h]
    exact continuous_const

/-- **Finite free additive convolution as a Haar expectation.** For complex matrices $A$ and $B$
of size $d$, the finite free additive convolution of their characteristic polynomials is the
expected characteristic polynomial of $A + UBU^*$ for $U$ distributed according to any
left-invariant Borel probability measure on the unitary group. The identity is coefficientwise.
The cited result, for $U$ distributed according to normalized Haar measure, is the special case.

Source: Marcus, Spielman, and Srivastava, [arXiv:1504.00350v2](https://arxiv.org/abs/1504.00350v2),
Theorem 2.10 and Corollary 2.7. -/
public theorem finiteFreeAdditiveConvolution_charpoly_coeff_haar {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ)
    [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin d) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [μ.IsMulLeftInvariant]
    [IsProbabilityMeasure μ]
    (k : ℕ) :
    (finiteFreeAdditiveConvolution d A.charpoly B.charpoly).coeff k =
      ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        let Q : Matrix (Fin d) (Fin d) ℂ := U
        (A + Q * B * Qᴴ).charpoly.coeff k ∂μ := by
  let G := Matrix.unitaryGroup (Fin d) ℂ
  let S := (Fin d → Bool) × Equiv.Perm (Fin d)
  let f (U : G) := (A + U.val * B * U.valᴴ).charpoly.coeff k
  let c := (finiteFreeAdditiveConvolution d A.charpoly B.charpoly).coeff k
  let N : ℂ := Fintype.card S
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hf : Integrable f μ := by
    let _ : CompactSpace G := compactSpace_unitaryGroup d
    have hV : Continuous (Subtype.val : G → Matrix (Fin d) (Fin d) ℂ) := continuous_subtype_val
    have hc : Continuous f := (continuous_charpolyCoeff k).comp
      (continuous_const.add ((hV.matrix_mul continuous_const).matrix_mul hV.matrix_conjTranspose))
    obtain ⟨C, hC⟩ := (isCompact_range hc.norm).bddAbove
    exact (integrable_const C).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun U ↦ hC (Set.mem_range_self U))
  -- Averaging over the translates of any fixed U gives the same coefficient.
  have hpoint (U : G) : c = (∑ s : S, f (signedPermUnitary s * U)) / N := by
    have hU : U.valᴴ * U.val = 1 := Matrix.UnitaryGroup.star_mul_self U
    have hchar : (U.val * B * U.valᴴ).charpoly = B.charpoly := by
      rw [Matrix.charpoly_mul_comm (U.val * B), ← Matrix.mul_assoc, hU, one_mul]
    have h := finiteFreeAdditiveConvolution_charpoly_coeff_signedPerm A (U.val * B * U.valᴴ) k
    rw [hchar] at h
    refine h.trans (congrArg (fun x : ℂ ↦ x / N) ?_)
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    let Q : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.diagonal (fun i ↦ if s.1 i then 1 else -1) * s.2.permMatrix ℂ
    change (A + Q * (U.val * B * U.valᴴ) * Qᴴ).charpoly.coeff k =
      (A + (Q * U.val) * B * (Q * U.val)ᴴ).charpoly.coeff k
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hsum : (∫ U : G, (∑ s : S, f (signedPermUnitary s * U)) ∂μ) =
      N * ∫ U : G, f U ∂μ := by
    rw [integral_finsetSum Finset.univ (fun s _ ↦ hf.comp_mul_left (signedPermUnitary s))]
    simp only [integral_mul_left_eq_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N, S]
  calc
    c = ∫ _ : G, c ∂μ := by
      simpa only [probReal_univ, one_smul] using (integral_const (μ := μ) c).symm
    _ = ∫ U : G, (∑ s : S, f (signedPermUnitary s * U)) / N ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = ∫ U : G, f U ∂μ := by rw [integral_div, hsum, mul_comm N, mul_div_cancel_right₀ _ hN]

end Polynomial
