/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.VectorMeasure.SingularVariationAdd

open Set MeasureTheory
open scoped ENNReal

private lemma distinct_atoms {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    (a : V) (b : W) : VectorMeasure.dirac false a ⟂ᵥ VectorMeasure.dirac true b := by
  refine ⟨{true}, measurableSet_singleton _, ?_, ?_⟩
  · intro t ht
    exact VectorMeasure.dirac_apply_of_notMem fun hf ↦ Bool.noConfusion (ht hf)
  · intro t ht
    exact VectorMeasure.dirac_apply_of_notMem fun hh ↦ ht hh (mem_singleton _)

-- Opposite atoms work even with different target groups.
example : (VectorMeasure.dirac false (-1 : ℝ)).variation ⟂ₘ
    (VectorMeasure.dirac true (1 : ℂ)).variation :=
  (VectorMeasure.mutuallySingular_iff_variations _ _).mp (distinct_atoms _ _)

-- Reverse direction, including one zero summand.
example (v : ComplexMeasure Bool) : (0 : SignedMeasure Bool) ⟂ᵥ v :=
  (VectorMeasure.mutuallySingular_iff_variations _ _).mpr (by simp)

-- The component test works in either direction for arbitrary complex masses on two points.
example (v w : ComplexMeasure Bool) (h : v ⟂ᵥ w) : v.re ⟂ᵥ w ∧ v.im ⟂ᵥ w :=
  ((v.mutuallySingular_variations_parts_tfae w).out 1 3).mp h

example (v w : ComplexMeasure Bool) (hr : v.re ⟂ᵥ w) (hi : v.im ⟂ᵥ w) : v ⟂ᵥ w :=
  ((v.mutuallySingular_variations_parts_tfae w).out 1 3).mpr (And.intro hr hi)

-- Opposite signs on separate atoms do not cancel in variation.
example :
    (VectorMeasure.dirac false (1 : ℝ) + VectorMeasure.dirac true (-1)).variation univ = 2 := by
  rw [VectorMeasure.variation_add_of_mutuallySingular (distinct_atoms _ _)]
  norm_num [add_apply]

-- The second conclusion is an identity about the real variation norm, not the complex total mass.
example : (VectorMeasure.dirac false (1 : ℂ) + VectorMeasure.dirac true (-1)).variation.real univ =
    2 := by
  rw [(ComplexMeasure.variation_and_norm_add_of_mutuallySingular (distinct_atoms _ _)).2]
  norm_num [Measure.real]
