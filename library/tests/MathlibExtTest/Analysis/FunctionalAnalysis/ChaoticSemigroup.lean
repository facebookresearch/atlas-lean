/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.ChaoticSemigroup

/-!
# Tests for chaotic `C₀`-semigroups

The refutation gives one semigroup that is chaotic while none of its operators is. The constant
semigroup on `ℂ` separates the two conditions of chaos, and on the zero space the identity operator
is chaotic.
-/

open MathlibExt.Analysis.ChaoticSemigroupOperatorsOWR1323Problem013Wanted

/-- Some chaotic `C₀`-semigroup contains no chaotic operator. -/
example : ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X)
    (_ : TopologicalSpace.SeparableSpace X) (T : NNReal → X →L[ℂ] X),
    IsCZeroSemigroup T ∧ IsChaoticSemigroup T ∧ ∀ t > 0, ¬ IsChaoticOperator (T t) := by
  by_contra! h
  exact chaoticSemigroupSomeOperatorChaotic_refuted fun X _ _ _ _ T hT hc =>
    h X _ _ inferInstance inferInstance T hT hc

/-- The constant semigroup on `ℂ` is a `C₀`-semigroup. -/
example : IsCZeroSemigroup fun _ => ContinuousLinearMap.id ℂ ℂ :=
  ⟨rfl, fun _ _ => rfl, fun _ => continuous_const⟩

/-- Every point of the constant semigroup on `ℂ` is periodic. -/
example : Dense {x : ℂ | ∃ t > (0 : NNReal), (fun _ => ContinuousLinearMap.id ℂ ℂ) t x = x} :=
  fun _ => subset_closure ⟨1, one_pos, rfl⟩

/-- The constant semigroup on `ℂ` is not chaotic: its orbits are single points. -/
example : ¬ IsChaoticSemigroup fun _ => ContinuousLinearMap.id ℂ ℂ := by
  rintro ⟨⟨x, hx⟩, -⟩
  simp [dense_iff_closure_eq] at hx

/-- On the zero space the identity is chaotic. -/
example : IsChaoticOperator (ContinuousLinearMap.id ℂ PUnit) :=
  ⟨⟨0, fun _ => subset_closure ⟨0, rfl⟩⟩, fun _ => subset_closure ⟨1, le_rfl, rfl⟩⟩
