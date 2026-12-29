/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Quotient.ReciprocalScaling.Sections
import Mathlib.Tactic

/-!
# Marked tests on the line, both hyperbola branches, both axes and the fixed point
-/

noncomputable section
open Set Function Filter Topology Topology.ReciprocalScaling
open scoped Topology.ReciprocalScaling
namespace ReciprocalScalingTest

example : (Quotient.mk _ (-2 : ℝ) : LineQ) = Quotient.mk _ (3:ℝ) := (line_test ..).mpr (by norm_num)
example : (Quotient.mk _ (0 : ℝ) : LineQ) ≠ Quotient.mk _ (1:ℝ) := by
  intro e; exact one_ne_zero (((line_test 0 1).mp e).mp rfl)
example : MulAction.stabilizer ℝˣ (0:ℝ) = ⊤ := by simp [line_stabilizer]
example : label 2 (-3) = label (-1) 6 := (plane_orbits ..).mpr (by norm_num)
example : label 0 2 ≠ label (-2) 0 := by simp [plane_orbits]
example : label (-4) 0 = horizontal 0 := by simp [horizontal,plane_orbits]
example : MulAction.stabilizer ℝˣ ((0,2) : ℝ × ℝ) = ⊥ := by rw [isotropy]; norm_num
example : MulAction.stabilizer ℝˣ ((0,0) : ℝ × ℝ) = ⊤ := by simp [isotropy]
example : IsOpen (product ⁻¹' Ioo (-1:ℝ) 1) ∧ tip ∈ product ⁻¹' Ioo (-1:ℝ) 1 ∧
    horizontal 2 ∉ product ⁻¹' Ioo (-1:ℝ) 1 := by
  refine ⟨isOpen_Ioo.preimage product_continuous,?_,?_⟩ <;>
    simp only [mem_preimage,tip_read,horizontal_read,mem_Ioo] <;> norm_num
example : range horizontal ∪ range vertical = {tip}ᶜ := cover
example : left (-2) = right (-2) := (doubled_line.2.2.2 ..).mpr ⟨rfl,by norm_num⟩
example : left 0 ≠ right 0 := by simp [doubled_line.2.2.2]
example : ¬ Disjoint (𝓝 (left 0)) (𝓝 (right 0)) := inseparate_axes
example : T1Space Punctured ∧ ¬ T2Space Punctured := separation.2
example (a : FreePlane) : free_quotient (Quotient.mk _ a) = freeProjection a := free_quotient_read a
example : reflection (T2Quotient.mk (label 2 (-3))) = -6 := by
  rw [reflection_read,product_read]; norm_num
example : T2Quotient.mk (horizontal 0) = T2Quotient.mk tip := by
  apply reflection.injective; rw [reflection_read,reflection_read,horizontal_read,tip_read]
example : RightInverse center product := center_read
example : Nat.card Sections = 3 := section_count

example : IsOpenQuotientMap product := product_open
example : ¬ ∃ s : C(Punctured, FreePlane), RightInverse s freeProjection := no_free_section

end ReciprocalScalingTest
