/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.CStarAlgebra.NormalWeight
import Mathlib.Analysis.InnerProductSpace.Dual

namespace CStarAlgebra.ScalarWeight.NormalWeightTests

open scoped ENNReal

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

private instance complexWStar : WStarAlgebra ℂ where
  exists_predual :=
    ⟨ℂ, inferInstance, inferInstance, inferInstance, ⟨(InnerProductSpace.toDual ℂ ℂ).symm⟩⟩

private theorem zero_normal : (zeroWeight ℂ).IsNormal :=
  ScottContinuous.const 0

-- An uncountable directed index type and the bound at infinity.
example : (zeroWeight ℂ).value (positiveZero ℂ) ≤ ⊤ ↔
    ∀ _ : ℝ, (zeroWeight ℂ).value (positiveZero ℂ) ≤ ⊤ :=
  zero_normal.le_iff (x := fun _ : ℝ => positiveZero ℂ) monotone_const
    (by rw [Set.range_const]; exact isLUB_singleton) ⊤

example : (zeroWeight ℂ).value (positiveZero ℂ) =
    ⨆ _ : ULift.{1} ℕ, (zeroWeight ℂ).value (positiveZero ℂ) :=
  zero_normal.map_iSup (x := fun _ : ULift.{1} ℕ => positiveZero ℂ) monotone_const
    (by rw [Set.range_const]; exact isLUB_singleton)

-- This weight is infinite away from zero.
open Classical in
private noncomputable def infiniteWeight : Weight ℂ where
  value a := if (a : ℂ) = 0 then 0 else ⊤
  zero_value := by simp [positiveZero]
  add_value a b := by
    simp only [positiveAdd, add_eq_zero_iff_of_nonneg a.property b.property]
    by_cases ha : (a : ℂ) = 0 <;> simp [ha]
  smul_value r a := by
    by_cases ha : (a : ℂ) = 0 <;> simp [positiveSmul, ha, ENNReal.mul_top']

private theorem infinite_normal : infiniteWeight.IsNormal := by
  apply (Weight.isNormal_iff_forall_le.{0, 0} infiniteWeight).mpr
  intro ι _ _ _ x _hx z hz b
  by_cases hb : b = ⊤
  · simp [hb]
  have test (a : PositiveElement ℂ) : infiniteWeight.value a ≤ b ↔ a ≤ positiveZero ℂ := by
    change _ ↔ (a : ℂ) ≤ 0
    have eq : ((a : ℂ) ≤ 0) ↔ (a : ℂ) = 0 :=
      ⟨fun h => le_antisymm h a.property, fun h => h.le⟩
    rw [eq]
    by_cases ha : (a : ℂ) = 0 <;> simp [infiniteWeight, ha, hb]
  simp only [test, isLUB_le_iff hz, Set.forall_mem_range, mem_upperBounds]

private noncomputable def unit : PositiveElement ℂ := leftSquare 1

example : (⨆ _ : ℝ, infiniteWeight.value unit) = ⊤ := by
  rw [iSup_const]
  simp [infiniteWeight, unit, leftSquare]

example : infiniteWeight.value unit = ⨆ _ : ℝ, infiniteWeight.value unit :=
  infinite_normal.map_iSup (x := fun _ : ℝ => unit) monotone_const
    (by rw [Set.range_const]; exact isLUB_singleton)

example : infiniteWeight.value unit ≤ 7 ↔ ∀ _ : ℝ, infiniteWeight.value unit ≤ 7 :=
  infinite_normal.le_iff (x := fun _ : ℝ => unit) monotone_const
    (by rw [Set.range_const]; exact isLUB_singleton) 7

-- The index order has incomparable elements. The net rises from zero to the unit.
open Classical in
private noncomputable def net (s : Set ℕ) : PositiveElement ℂ :=
  if 0 ∈ s then unit else positiveZero ℂ

example : (⨆ s, infiniteWeight.value (net s)) = ⊤ := by
  have hx : Monotone net := by
    intro s t h
    by_cases hs : 0 ∈ s
    · simp [net, hs, h hs]
    · rw [show net s = positiveZero ℂ by simp [net, hs]]
      exact (net t).property
  have htop : net Set.univ = unit := by simp [net]
  have hz : IsLUB (Set.range net) unit := by
    refine IsGreatest.isLUB ⟨⟨Set.univ, htop⟩, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact (hx (Set.subset_univ s)).trans_eq htop
  rw [← infinite_normal.map_iSup hx hz]
  simp [infiniteWeight, unit, leftSquare]

end CStarAlgebra.ScalarWeight.NormalWeightTests
