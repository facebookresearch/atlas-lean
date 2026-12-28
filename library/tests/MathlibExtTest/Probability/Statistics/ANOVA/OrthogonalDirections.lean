/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.ANOVA.OrthogonalDirections
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Checks for projection sums of squares in orthogonal directions -/

open ProbabilityTheory
open scoped RealInnerProductSpace

-- The two contributions are 9/2 and 1/2. The third coordinate contributes nothing.
example :
    let u : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![!₂[2, 2, 0], !₂[3, -3, 0]]
    let z : EuclideanSpace ℝ (Fin 3) := !₂[1, 2, 4]
    let w : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    let U := Submodule.span ℝ (Set.range u)
    ‖U.starProjection z‖ ^ 2 = 5 ∧ ⟪U.starProjection z, z⟫ = 5 ∧
      ‖U.starProjection w‖ ^ 2 = 0 := by
  intro u z w U
  have hu : ∀ i, u i ≠ 0 := by
    intro i hi
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hi
    fin_cases i <;> norm_num [u] at h
  have ho : Pairwise fun i j => ⟪u i, u j⟫ = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | norm_num [u, PiLp.inner_apply, Fin.sum_univ_three]
  have h := sum_sq_orthogonal_directions (q := 2) (d := 3) (by decide) (by decide) u hu ho
  have hz : ⟪U.starProjection z, z⟫ = 5 := by
    refine (h z).2.trans ?_
    norm_num [u, z, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  refine ⟨(h z).1.trans hz, hz, ((h w).1.trans (h w).2).trans ?_⟩
  norm_num [u, w, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

-- A single direction is also allowed in dimension one.
example (x z : EuclideanSpace ℝ (Fin 1)) (hx : x ≠ 0) :
    let u := fun _ : Fin 1 => x
    ‖(Submodule.span ℝ (Set.range u)).starProjection z‖ ^ 2 = ⟪x, z⟫ ^ 2 / ‖x‖ ^ 2 := by
  intro u
  have h := sum_sq_orthogonal_directions le_rfl le_rfl u (fun _ => hx) Subsingleton.pairwise z
  simpa only [Fin.sum_univ_one] using h.1.trans h.2
