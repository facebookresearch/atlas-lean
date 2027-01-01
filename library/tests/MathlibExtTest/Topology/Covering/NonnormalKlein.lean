/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.NonnormalKlein
import Mathlib.Tactic

noncomputable section

open KleinCover Set Function FundamentalGroup
open KleinBottle (doubleProjection)
open scoped unitInterval

namespace NonnormalKleinTest

local notation "A" => AddCircle (1 : ℝ)
local notation "B" => AddCircle (2 : ℝ)
local notation "T" => (A × B)

-- The representatives obey the rectangular glide relation, not merely an abstract
-- fundamental-group presentation of the surface.
example (u v : T) : doubleProjection u = doubleProjection v ↔ ∃ k : ZMod 2,
    (if k = 0 then v else (-v.1, v.2 + ((1 : ℝ) : B))) = u := by
  rw [point_eq_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, ite_eq_left rfl⟩
    · exact ⟨1, ite_eq_right one_ne_zero⟩
  · rintro ⟨k, h⟩
    by_cases hk : k = 0
    · exact Or.inl (by simpa only [ite_eq_left hk] using h.symm)
    · exact Or.inr (by simpa only [ite_eq_right hk] using h.symm)

private abbrev third : A := (((1/3 : ℝ)) : A)
private lemma t3 : 3 • third = 0 := by
  rw [← AddCircle.coe_nsmul, show 3 • (1/3 : ℝ) = 1 by norm_num, AddCircle.coe_period]
private lemma tn : third ≠ 0 := by
  have eq : ZMod.toAddCircle (1 : ZMod 3) = third := by
    simpa [third] using ZMod.toAddCircle_natCast (N := 3) 1
  rw [← eq, ne_eq, ZMod.toAddCircle_eq_zero]; decide
private abbrev a : {v : A // 3 • v = 0} := ⟨third, t3⟩
private abbrev zeroRoot : {v : A // 3 • v = 0} := ⟨0, smul_zero _⟩

-- The self-cover has three sheets even away from the marked fiber. Choosing the *other*
-- glide representative for the same target reverses the label of the same source point.
private abbrev z : T := ((↑(1/2 : ℝ) : A), (↑(1/4 : ℝ) : B))
private abbrev other : T := (-z.1, z.2 + ((1 : ℝ) : B))
private def u : {v : A // 3 • v = z.1} := ⟨↑(1/6 : ℝ), by
  rw [← AddCircle.coe_nsmul, show 3 • (1/6 : ℝ) = 1/2 by norm_num]⟩
private def u' : {v : A // 3 • v = other.1} := ⟨-u.val, by rw [smul_neg, u.property]⟩
example : doubleProjection other = doubleProjection z ∧
    (selfLabels other u').val = (selfLabels z u).val := by
  refine ⟨(point_eq_iff ..).mpr (Or.inr rfl), ?_⟩
  rw [selfLabels_apply, selfLabels_apply]; exact (point_eq_iff ..).mpr (Or.inr rfl)
example : (selfLabels z).symm ⟨doubleProjection (u.val, z.2), by
    change selfMap (doubleProjection (u.val, z.2)) = doubleProjection z
    rw [selfMap_point]; exact congrArg doubleProjection (Prod.ext u.property rfl)⟩ = u := by
  apply (selfLabels z).injective
  rw [Equiv.apply_symm_apply]; exact Subtype.ext (selfLabels_apply z u).symm
example : Nat.card (selfMap ⁻¹' {doubleProjection z}) = 3 ∧
    Nat.card (skewMap ⁻¹' {doubleProjection z}) = 6 :=
  ⟨self_card _, skew_card _⟩

-- Positive orientation: over the same sloping loop a lower third-turn is fixed. An upper
-- third-turn returns to zero *at height one*, not to zero at height zero.
example : (skewLabels.symm (skew_covering.monodromy (.mk slopeLoop) (skewLabels (a, false)))) =
    (a, false) := by rw [skew_lower, Equiv.symm_apply_apply]
example : skewLabels.symm (skew_covering.monodromy (.mk slopeLoop) (skewLabels (a, true))) =
    (zeroRoot, true) := by
  apply skewLabels.injective
  rw [Equiv.apply_symm_apply]; apply Subtype.ext; rw [skew_upper, skewLabels_apply]
  refine Prod.ext ?_ rfl
  change third + (↑(-4/3 : ℝ) : A) = 0
  rw [← AddCircle.coe_add, show (1/3 : ℝ) + -4/3 = -1 by norm_num, AddCircle.coe_neg,
    AddCircle.coe_period, neg_zero]

-- Nonnormal does not mean that there are no nonidentity deck transformations. A horizontal
-- third-turn is a genuine deck transformation of the skew torus cover.
private def turn : deck skewMap := ⟨Homeomorph.addLeft ((third, 0) : T), by
  funext v
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective v.1
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective v.2
  obtain rfl : ((x : A), (y : B)) = v := Prod.ext hx hy
  change skewMap (third + (x : A), (0 : B) + (y : B)) = _
  rw [zero_add, ← AddCircle.coe_add, skewMap_real, skewMap_real]
  apply congrArg doubleProjection; refine Prod.ext ?_ rfl
  rw [show 3 * ((1/3 : ℝ) + x) + y = (3*x + y) + 1 by ring,
    AddCircle.coe_add, AddCircle.coe_period, add_zero]⟩
example : turn ≠ 1 ∧ ¬ IsQuotientCoveringMap skewMap (deck skewMap) := by
  refine ⟨fun h ↦ tn ?_, skew_not_normal⟩
  have hh := congrArg (fun d : deck skewMap ↦ (d • (0 : T)).1) h
  change third + 0 = 0 at hh; simpa using hh

-- The obstruction concerns actual based subgroups, including at a nonzero marked sheet.
example : ¬ (mapOfEq ⟨selfMap, self_covering.continuous⟩ (selfLabels z u).property).range.Normal :=
  self_range_not_normal _
example : ¬ (mapOfEq ⟨skewMap, skew_covering.continuous⟩
    (skewLabels (a, true)).property).range.Normal :=
  skew_range_not_normal _

end NonnormalKleinTest
