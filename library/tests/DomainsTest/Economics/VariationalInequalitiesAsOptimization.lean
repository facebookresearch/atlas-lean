/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.VariationalInequalitiesAsOptimization
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

/-!
# Tests for variational inequalities as optimization

On the one-dimensional Euclidean space, use the nonconstant convex cost
`DomainsTest.Economics.VariationalInequalitiesAsOptimization.cost` given by the norm
and the identity force. The examples establish nonnegativity of the gap, characterize
its zeros and minimizers as the origin, exhibit an attained zero minimum, and show
that the unit vector has a positive gap and is not a minimizer. A constant force of
norm two gives a second instance with no solution and no attained zero minimum.

## Main results

The examples exercise all four conclusions and both solution-existence cases. They use:

* `DomainsTest.Economics.VariationalInequalitiesAsOptimization.cost`
* `DomainsTest.Economics.VariationalInequalitiesAsOptimization.cost_convex`
* `DomainsTest.Economics.VariationalInequalitiesAsOptimization.cost_lsc`
* `DomainsTest.Economics.VariationalInequalitiesAsOptimization.point`
* `DomainsTest.Economics.VariationalInequalitiesAsOptimization.gap`
* `DomainsTest.Economics.VariationalInequalitiesAsOptimization.solves`
* `DomainsTest.Economics.VariationalInequalitiesAsOptimization.solves_iff`
* `DomainsTest.Economics.VariationalInequalitiesAsOptimization.origin_solves`
* `DomainsTest.Economics.VariationalInequalitiesAsOptimization.largeGap`
* `DomainsTest.Economics.VariationalInequalitiesAsOptimization.no_solution`

## References

A. Jofré, R. T. Rockafellar and R. J-B. Wets, *Variational inequalities and economic
equilibrium*, Mathematics of Operations Research 32(1):32–50, 2007,
https://doi.org/10.1287/moor.1060.0233, Section 3, Proposition 2, (3.12)–(3.13), page 39.
-/

namespace DomainsTest.Economics.VariationalInequalitiesAsOptimization

open scoped InnerProductSpace
open MathlibExt.Analysis.Convex.FenchelMoreau
open WantedExt.Economics.VariationalInequalitiesAsOptimizationWanted

private noncomputable def cost (v : EuclideanSpace ℝ (Fin 1)) : EReal := (‖v‖ : ℝ)

private theorem cost_convex :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | cost p.1 ≤ (p.2 : EReal)} := by
  simpa only [cost, EReal.coe_le_coe_iff, Set.mem_univ, true_and] using
    (convexOn_norm
      (convex_univ : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))))).convex_epigraph

private theorem cost_lsc : LowerSemicontinuous cost :=
  (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous

private noncomputable def point (v : EuclideanSpace ℝ (Fin 1)) :
    {v : EuclideanSpace ℝ (Fin 1) // cost v ≠ ⊤} := ⟨v, EReal.coe_ne_top _⟩

private noncomputable def gap (v : {v : EuclideanSpace ℝ (Fin 1) // cost v ≠ ⊤}) :
    EReal := cost v + fenchelConj cost (innerSL ℝ (-(v : EuclideanSpace ℝ (Fin 1)))) +
      ((⟪(v : EuclideanSpace ℝ (Fin 1)), (v : EuclideanSpace ℝ (Fin 1))⟫_ℝ : ℝ) : EReal)

private def solves (v : {v : EuclideanSpace ℝ (Fin 1) // cost v ≠ ⊤}) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 1),
    cost v + ((⟪-(v : EuclideanSpace ℝ (Fin 1)),
      u - (v : EuclideanSpace ℝ (Fin 1))⟫_ℝ : ℝ) : EReal) ≤ cost u

private theorem solves_iff (v : {v : EuclideanSpace ℝ (Fin 1) // cost v ≠ ⊤}) :
    solves v ↔ (v : EuclideanSpace ℝ (Fin 1)) = 0 := by
  constructor
  · intro hv
    have h := hv 0
    have hreal : ‖(v : EuclideanSpace ℝ (Fin 1))‖ +
        ‖(v : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ≤ 0 := by
      simpa only [cost, zero_sub, inner_neg_left, inner_neg_right, neg_neg,
        real_inner_self_eq_norm_sq, ← EReal.coe_add, norm_zero, EReal.coe_le_coe_iff]
        using h
    have hn := norm_nonneg (v : EuclideanSpace ℝ (Fin 1))
    have hs := sq_nonneg ‖(v : EuclideanSpace ℝ (Fin 1))‖
    have hz : ‖(v : EuclideanSpace ℝ (Fin 1))‖ = 0 := by linarith
    exact norm_eq_zero.mp hz
  · intro hv u
    simpa only [cost, hv, norm_zero, neg_zero, inner_zero_left, EReal.coe_zero,
      add_zero] using (EReal.coe_le_coe_iff.mpr (norm_nonneg u))

private theorem origin_solves : solves (point 0) := solves_iff (point 0) |>.mpr rfl

private noncomputable def largeGap
    (v : {v : EuclideanSpace ℝ (Fin 1) // cost v ≠ ⊤}) : EReal :=
  cost v + fenchelConj cost (innerSL ℝ (-(-((2 : ℝ) • EuclideanSpace.single 0 1)))) +
    ((⟪(v : EuclideanSpace ℝ (Fin 1)), -((2 : ℝ) • EuclideanSpace.single 0 1)⟫_ℝ : ℝ) : EReal)

private theorem no_solution :
    ¬∃ v : {v : EuclideanSpace ℝ (Fin 1) // cost v ≠ ⊤},
      ∀ u : EuclideanSpace ℝ (Fin 1),
        cost v + ((⟪-(-((2 : ℝ) • EuclideanSpace.single 0 1)),
          u - (v : EuclideanSpace ℝ (Fin 1))⟫_ℝ : ℝ) : EReal) ≤ cost u := by
  rintro ⟨v, hv⟩
  have h := hv ((v : EuclideanSpace ℝ (Fin 1)) + EuclideanSpace.single 0 1)
  have hreal : ‖(v : EuclideanSpace ℝ (Fin 1))‖ + 2 ≤
      ‖(v : EuclideanSpace ℝ (Fin 1)) + EuclideanSpace.single 0 1‖ := by
    simpa [cost, real_inner_smul_left, EuclideanSpace.inner_single_left, ← EReal.coe_add]
      using h
  have hunit : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ = 1 :=
    EuclideanSpace.orthonormal_single.norm_eq_one 0
  have hbound := norm_add_le (v : EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single 0 1)
  rw [hunit] at hbound
  linarith

example (v : {v : EuclideanSpace ℝ (Fin 1) // cost v ≠ ⊤}) : (0 : EReal) ≤ gap v := by
  exact (variationalInequality_optimization cost (fun _ => EReal.coe_ne_bot _)
    ⟨0, EReal.coe_ne_top _⟩ cost_convex cost_lsc Subtype.val).1 v

example (v : {v : EuclideanSpace ℝ (Fin 1) // cost v ≠ ⊤}) :
    gap v = 0 ↔ (v : EuclideanSpace ℝ (Fin 1)) = 0 := by
  exact (variationalInequality_optimization cost (fun _ => EReal.coe_ne_bot _)
    ⟨0, EReal.coe_ne_top _⟩ cost_convex cost_lsc Subtype.val).2.1 v |>.symm.trans (solves_iff v)

example : ∃ v, gap v = 0 ∧ IsMinOn gap Set.univ v := by
  exact (variationalInequality_optimization cost (fun _ => EReal.coe_ne_bot _)
    ⟨0, EReal.coe_ne_top _⟩ cost_convex cost_lsc Subtype.val).2.2.1.mp ⟨point 0, origin_solves⟩

example (v : {v : EuclideanSpace ℝ (Fin 1) // cost v ≠ ⊤}) :
    IsMinOn gap Set.univ v ↔ (v : EuclideanSpace ℝ (Fin 1)) = 0 := by
  exact (variationalInequality_optimization cost (fun _ => EReal.coe_ne_bot _)
    ⟨0, EReal.coe_ne_top _⟩ cost_convex cost_lsc Subtype.val).2.2.2
      ⟨point 0, origin_solves⟩ v |>.symm.trans (solves_iff v)

example : (0 : EReal) < gap (point (EuclideanSpace.single 0 1)) ∧
    ¬IsMinOn gap Set.univ (point (EuclideanSpace.single 0 1)) := by
  have h := variationalInequality_optimization cost (fun _ => EReal.coe_ne_bot _)
    ⟨0, EReal.coe_ne_top _⟩ cost_convex cost_lsc Subtype.val
  have hn : ¬solves (point (EuclideanSpace.single 0 1)) := by
    rw [solves_iff]
    intro hz
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hz
    simp [point] at hcoord
  refine ⟨lt_of_le_of_ne (h.1 _) ?_, ?_⟩
  · exact fun hz => hn ((h.2.1 _).mpr hz.symm)
  · exact fun hm => hn ((h.2.2.2 ⟨point 0, origin_solves⟩ _).mpr hm)

example : ¬∃ v, largeGap v = 0 ∧ IsMinOn largeGap Set.univ v := by
  exact (variationalInequality_optimization cost (fun _ => EReal.coe_ne_bot _)
    ⟨0, EReal.coe_ne_top _⟩ cost_convex cost_lsc
      (fun _ => -((2 : ℝ) • EuclideanSpace.single 0 1))).2.2.1.not.mp no_solution

end DomainsTest.Economics.VariationalInequalitiesAsOptimization
