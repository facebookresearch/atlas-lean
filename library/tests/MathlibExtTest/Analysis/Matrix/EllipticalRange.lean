/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.EllipticalRange
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith

open Matrix Polynomial
open scoped Matrix.Norms.Frobenius ComplexConjugate
open MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorffWanted (numericalRange)

namespace MathlibExtTest.Analysis.Matrix.EllipticalRange

private abbrev tri (a b c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a, c; 0, b]

private lemma split (a b c : ℂ) : (tri a b c).charpoly = (X - C a) * (X - C b) := by
  rw [charpoly_fin_two]; simp [tri, trace, Fin.sum_univ_two, det_fin_two]; ring

private lemma minor_sq (a b c : ℂ) :
    (Real.sqrt (‖tri a b c‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2)) ^ 2 = ‖c‖ ^ 2 := by
  have h : ‖tri a b c‖ ^ 2 = ‖a‖ ^ 2 + ‖c‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp [tri, Fin.sum_univ_two, Real.sq_sqrt (by positivity : 0 ≤ ‖a‖^2 + ‖c‖^2 + ‖b‖^2)]
  rw [h, show ‖a‖^2 + ‖c‖^2 + ‖b‖^2 - ‖a‖^2 - ‖b‖^2 = ‖c‖^2 by ring, Real.sq_sqrt (sq_nonneg _)]

-- For a diagonal matrix the minor axis is zero, and the closed ellipse is exactly the segment,
-- including a single point when a = b.
example (a b : ℂ) : MetaMathlibExt.numericalRange (tri a b 0) = segment ℝ a b := by
  rw [numericalRange_fin_two_eq_ellipse _ a b (split a b 0)]
  ext z
  simp only [Set.mem_ofPred_eq, minor_sq, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
    sq_le_sq₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)]
  have htri := dist_triangle a z b
  rw [mem_segment_iff_wbtw, ← dist_add_dist_eq_iff, dist_comm a z]
  rw [dist_comm a z] at htri
  simp only [dist_eq_norm] at htri ⊢
  exact ⟨fun h => le_antisymm h htri, fun h => h.le⟩

-- A Jordan block with eigenvalue i and superdiagonal 2 has radius one. The operator API
-- centers the disk at -i; the reflected center detects an accidental swap of inner-product slots.
example : numericalRange (toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (tri Complex.I Complex.I 2)) =
    Metric.closedBall (-Complex.I) 1 := by
  rw [numericalRange_toEuclideanCLM_fin_two_eq_ellipse _ _ _ (split Complex.I Complex.I 2)]
  ext z
  simp only [Set.mem_ofPred_eq, Complex.conj_I, minor_sq, sub_self, norm_zero,
    zero_pow (by decide : 2 ≠ 0), zero_add, Metric.mem_closedBall, dist_eq_norm]
  norm_num
  constructor <;> intro h <;> nlinarith [norm_nonneg (z + Complex.I)]

-- A proper ellipse: foci 0 and 4, full minor axis 3 and full major axis 5.
example : MetaMathlibExt.numericalRange (tri 0 4 3) = {z : ℂ | ‖z‖ + ‖z - 4‖ ≤ 5} := by
  rw [numericalRange_fin_two_eq_ellipse _ _ _ (split 0 4 3)]
  ext z; simp only [Set.mem_ofPred_eq, minor_sq, sub_zero]
  norm_num
  constructor <;> intro h <;> nlinarith [norm_nonneg z, norm_nonneg (z - 4)]

end MathlibExtTest.Analysis.Matrix.EllipticalRange
