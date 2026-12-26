/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.ShapeRegularAffineScaling

open Affine MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.ShapeRegularAffineScalingWanted
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev (MemSobolevOn multiIndices)

namespace MathlibExtTest.Analysis.Numerical.ShapeRegularAffineScaling

variable {d : ℕ}

-- At order zero the only multi-index is zero, even in dimension zero.
example : scalingConstant d 0 = 1 := by
  have hs : (multiIndices d 0).filter (fun α => ∑ i, α i = 0) = {0} := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro h
      funext i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h.2 i
        (Finset.mem_univ i)
    · rintro rfl
      simp [multiIndices]
      rfl
  rw [scalingConstant, hs]
  simp

-- The Jacobian disappears at p equal to infinity for every order.
example [NeZero d] (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (R S : Simplex ℝ (E d) d) (e : E d ≃L[ℝ] E d) (b : E d)
      (_ : Set.BijOn (fun x => e x + b) (simplexSet R) (simplexSet S)) (v : E d → ℝ)
      (_ : MemSobolevOn m ⊤ (simplexSet S) v),
      sobolevSeminorm m ⊤ (simplexSet R) (fun x => v (e x + b)) ≤
        ENNReal.ofReal C * (ENNReal.ofReal ‖e.toContinuousLinearMap‖) ^ m *
          sobolevSeminorm m ⊤ (simplexSet S) v := by
  obtain ⟨C, hC, h⟩ := (shape_regular_affine_scaling (d := d)).1 m
  refine ⟨C, hC, ?_⟩
  intro R S e b he v hv
  simpa using (h R R.inradius_pos ⊤ le_top S S.inradius_pos e b he v hv).2.2

-- The identity map shows that every filled simplex contains a full diameter of its insphere.
example [NeZero d] (S : Simplex ℝ (E d) d) :
    2 * S.inradius ≤ Metric.diam (simplexSet S) := by
  have h := (shape_regular_affine_scaling (d := d)).2.1 S S.inradius_pos S S.inradius_pos
    (ContinuousLinearEquiv.refl ℝ (E d)) 0 (by
      have heq : (fun x => ContinuousLinearEquiv.refl ℝ (E d) x + 0) = id := by
        funext x
        exact add_zero x
      rw [heq]
      exact Set.bijOn_id _)
  have hb : 1 ≤ Metric.diam (simplexSet S) / (2 * S.inradius) := by simpa using h.1
  simpa using (le_div_iff₀ (mul_pos zero_lt_two S.inradius_pos)).mp hb

end MathlibExtTest.Analysis.Numerical.ShapeRegularAffineScaling
