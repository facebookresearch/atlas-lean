/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Analysis.Calculus.HadamardLemma

@[expose] public section

open scoped ContDiff

namespace MathlibExtTest.Analysis.Calculus.HadamardLemma

/-- At the base point the segment average is the derivative itself. -/
example (a : ℝ) : segmentAverageFDeriv (fun x : ℝ ↦ x ^ 2) a a = fderiv ℝ (fun x : ℝ ↦ x ^ 2) a :=
  segmentAverageFDeriv_self _ _

/-- The integral form for `x ↦ x ^ 2` on the whole line. -/
example (a x : ℝ) :
    x ^ 2 = a ^ 2 + segmentAverageFDeriv (fun x : ℝ ↦ x ^ 2) a x (x - a) :=
  convex_univ.eq_add_segmentAverageFDeriv_apply_sub isOpen_univ
    (by fun_prop : ContDiff ℝ 1 fun x : ℝ ↦ x ^ 2).contDiffOn (Set.mem_univ a) (Set.mem_univ x)

/-- The basis form for the product of the two coordinates of the plane, around the origin,
on the open unit ball: the coefficient maps are smooth and take the partial derivatives at the
origin (here zero) as values there. -/
example : ∃ g : Fin 2 → (Fin 2 → ℝ) → ℝ,
    (∀ i, ContDiffOn ℝ ∞ (g i) (Metric.ball 0 1)) ∧
      (∀ i, g i 0 = fderiv ℝ (fun x : Fin 2 → ℝ ↦ x 0 * x 1) 0 (Pi.basisFun ℝ (Fin 2) i)) ∧
      ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) 1,
        x 0 * x 1 = (0 : Fin 2 → ℝ) 0 * (0 : Fin 2 → ℝ) 1 +
          ∑ i, (Pi.basisFun ℝ (Fin 2)).repr (x - 0) i • g i x := by
  refine (convex_ball (0 : Fin 2 → ℝ) 1).exists_contDiffOn_eq_add_sum_basis
    (f := fun x : Fin 2 → ℝ ↦ x 0 * x 1) (Pi.basisFun ℝ (Fin 2)) (n := ⊤) Metric.isOpen_ball
    (Metric.mem_ball_self one_pos) ?_
  exact (by fun_prop : ContDiff ℝ ∞ fun x : Fin 2 → ℝ ↦ x 0 * x 1).contDiffOn.of_le
    (by simp)

/-- A `C¹` function has a continuous (`C⁰`) Hadamard coefficient. -/
example {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (a : ℝ) :
    ContinuousOn (segmentAverageFDeriv f a) Set.univ :=
  (ContDiffOn.segmentAverageFDeriv (n := 0) convex_univ isOpen_univ (Set.mem_univ a)
    (by simpa using hf.contDiffOn)).continuousOn

end MathlibExtTest.Analysis.Calculus.HadamardLemma
