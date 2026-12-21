/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.NDRPair

/-! # Tests for product NDR data and the cylinder criterion -/

open Set Topology ContinuousMap
open scoped unitInterval

namespace MathlibExtTest.NDRPair
noncomputable section

-- This choice has a genuine height-one point, even though its homotopy contracts all of I.
private def intervalPair : NDRPair ({0} : Set I) where
  height := .id I
  zero_iff _ := Iff.rfl
  deform := ⟨fun z ↦ unitInterval.symm z.1 * z.2,
    (((continuous_subtype_val.comp unitInterval.continuous_symm).comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  start t := by change unitInterval.symm 0 * t = t; simp
  fixed t x hx := by change x = 0 at hx; subst x; exact mul_zero _
  finish x _ := by change unitInterval.symm 1 * x = 0; simp

private abbrev half : I := ⟨1 / 2, by norm_num, by norm_num⟩

-- At unequal heights the smaller-height coordinate runs to completion. The OTHER
-- coordinate runs only partway, so a coordinatewise simultaneous contraction is wrong.
example : (intervalPair.prod intervalPair).deform (1, half, 1) = (0, half) ∧
    (intervalPair.prod intervalPair).deform (1, 1, half) = (half, 0) := by
  have small : projIcc (0 : ℝ) 1 zero_le_one ((half : ℝ) / 1) = half := by
    rw [div_one, projIcc_val]
  have full : projIcc (0 : ℝ) 1 zero_le_one (1 / (half : ℝ)) = 1 :=
    projIcc_of_right_le _ (by norm_num [half])
  constructor <;> rw [NDRPair.prod_deform] <;>
    simp only [intervalPair, coe_mk, id_apply, Set.Icc.coe_one, small, full, one_mul,
      unitInterval.symm_one, zero_mul, mul_one] <;> norm_num [half, unitInterval.symm]

example : ¬ (intervalPair.prod intervalPair).IsDR := by
  intro h; have e := h (1, 1); rw [NDRPair.prod_height] at e
  change min (1 : I) 1 < 1 at e; simp at e

-- Erasing a hypothesis would be wrong in ordinary topology. On an indiscrete two-point
-- space, one can retract the cylinder onto its bottom and a single side, but that side's
-- base is not even closed and hence cannot be the zero set of an NDR height.
private def Fog := Bool
private instance : TopologicalSpace Fog := ⊤
private abbrev a : Fog := (false : Bool)
private abbrev b : Fog := (true : Bool)
private abbrev A : Set Fog := {a}
private abbrev S : Set (I × Fog) := Prod.fst ⁻¹' ({0} : Set I) ∪ Prod.snd ⁻¹' A

example : (∃ r : C(I × Fog, S), Function.LeftInverse r Subtype.val) ∧ ¬ Nonempty (NDRPair A) := by
  classical
  let pick (z : I × Fog) : Fog := if z.1 = 0 then z.2 else a
  have c : Continuous pick := continuous_top
  have image (z : I × Fog) : (z.1, pick z) ∈ S := by
    by_cases h : z.1 = 0
    · exact Or.inl h
    · exact Or.inr (show pick z = a by simp [pick, h])
  let r : C(I × Fog, S) := ⟨fun z ↦ ⟨(z.1, pick z), image z⟩,
    (continuous_fst.prodMk c).subtype_mk image⟩
  refine ⟨⟨r, ?_⟩, ?_⟩
  · rintro ⟨⟨t, x⟩, ht | hx⟩
    · change t = 0 at ht; subst t; apply Subtype.ext; exact Prod.ext rfl (by simp [pick, r])
    · change x = a at hx; subst x; apply Subtype.ext; exact Prod.ext rfl (by simp [pick, r])
  · rintro ⟨d⟩; have hc := d.isClosed.isOpen_compl
    rcases (TopologicalSpace.isOpen_top_iff _).mp hc with h | h
    · have hb : b ∈ Aᶜ := by change (true : Bool) ≠ false; decide
      rw [h] at hb; exact hb
    · have ha : a ∈ Aᶜ := h.symm ▸ mem_univ a
      exact ha rfl

end
end MathlibExtTest.NDRPair
