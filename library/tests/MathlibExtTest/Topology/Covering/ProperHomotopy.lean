/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Covering.ProperHomotopy
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real

/-! Infinite-sheet examples, reversal of time, and the role of compact base parameters. -/

noncomputable section
open CoverProperHomotopy ContinuousMap Topology Function
open scoped unitInterval
namespace CoverProperHomotopyTest

-- Translation by a nonconstant phase lifts a cylinder over the compact circle. The
-- conclusion is joint properness, not that the covering ℝ → ℝ/ℤ is proper.
example (v : C(I, ℝ)) : IsProperMap (fun z : I × ℝ ↦ z.2 + v z.1) := by
  let q : C(ℝ, UnitAddCircle) := ⟨(↑), continuous_quotient_mk'⟩
  let H : C(I × UnitAddCircle, UnitAddCircle) := ⟨fun z ↦ z.2 + q (v z.1), by fun_prop⟩
  let L : C(I × ℝ, ℝ) := ⟨fun z ↦ z.2 + v z.1, by fun_prop⟩
  apply (cylinder_iff (AddCircle.isCoveringMap_coe (1 : ℝ)) H q L
    (fun t x ↦ AddCircle.coe_add 1 x (v t)) (1 : I)).mpr
  exact (Homeomorph.addRight (v 1)).isProperMap

-- Sharpness: through the identity cover of a noncompact parameter base ℝ, a cylinder
-- starting at the identity may end in the constant map. Its total map is not proper.
example : IsProperMap (fun x : ℝ ↦ ((1 : ℝ) - (0 : I)) * x) ∧
    ¬ IsProperMap (fun z : I × ℝ ↦ (1 - (z.1 : ℝ)) * z.2) := by
  constructor
  · change IsProperMap (fun x : ℝ ↦ (1 - 0) * x)
    simp only [sub_zero, one_mul]; exact isProperMap_id
  · intro h
    have slice := h.comp (((isProperMap_const (X := PUnit.{1}) (1 : I)).prodMap
      isProperMap_id).comp
      (Homeomorph.punitProd ℝ).symm.isProperMap)
    have zero : IsProperMap (fun _ : ℝ ↦ (0 : ℝ)) := by
      convert! slice using 1; ext x; change 0 = (1 - (1 : ℝ)) * x; ring
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ))
      ((isProperMap_const_iff (0 : ℝ)).mp zero)

-- A marked universal lift need not fix zero, even for the identity of the circle. The
-- proper inverse and both proper cylinders exist with the forward sheet fixed at one.
example : ∃ (F G : C(ℝ, ℝ)), F 0 = 1 ∧ IsProperMap F ∧ IsProperMap G ∧
    ProperlyHomotopic (G.comp F) (.id ℝ) ∧ ProperlyHomotopic (F.comp G) (.id ℝ) := by
  let _ : LocallyPathConnectedSpace UnitAddCircle :=
    (isQuotientMap_quotient_mk' (s := QuotientAddGroup.leftRel
      (AddSubgroup.zmultiples (1 : ℝ)))).locallyPathConnectedSpace
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨F, hf, _, pf, G, _, pg, h, k⟩ := based cov cov (HomotopyEquiv.refl UnitAddCircle)
    (0 : ℝ) (1 : ℝ) (by change (↑(1 : ℝ) : UnitAddCircle) = 0; exact AddCircle.coe_period 1)
  exact ⟨F, G, hf, pf, pg, h, k⟩

end CoverProperHomotopyTest
