/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.CircleNorm
import Mathlib.Tactic

noncomputable section

open CoverNorm Function Set
open scoped unitInterval

namespace CircleNormTest

private def scale (k : ℤ) : C(UnitAddCircle, UnitAddCircle) := k • ContinuousMap.id _

private lemma degree (k : ℤ) : winding (scale k) (AddCircle.zsmulLoop 1 0 1) = k := by
  let c := AddCircle.zsmulLoop 1 0 1
  let l : C(unitInterval, ℝ) := ⟨fun t ↦ (k : ℝ) * t, continuous_const.mul continuous_subtype_val⟩
  have h : ((↑) : ℝ → UnitAddCircle) ∘ l = (c.map (scale k).continuous) := by
    funext t
    change ((↑k * (t : ℝ) : ℝ) : UnitAddCircle) = k • c t
    rw [← zsmul_eq_mul, AddCircle.coe_zsmul]
    congr 1
    simp [c, AddCircle.zsmulLoop]
  apply Int.cast_injective (α := ℝ)
  change (AddCircle.windingNumber (.of (.mk (c.map (scale k).continuous))) : ℝ) = _
  rw [AddCircle.windingNumber_eq_div _ l h]
  change (((k : ℝ) * 1 - k * 0) / 1) = _
  ring

-- One full circuit in the connected cover, not one circuit for each sheet.
example (k : ℤ) : winding (powerNorm 5 (scale k)) (AddCircle.zsmulLoop 1 0 1) = k := by
  rw [power_winding, degree]

private abbrev turn := (split_cover 2 3).monodromyPerm 0 (.of (.mk (AddCircle.zsmulLoop 1 0 1)))
private abbrev roots := splitRoots 2 3

-- All five physical points are accounted for, including the orientation of each step.
example (j : ZMod 2) : (roots (.inl j)).val = Sum.inl (ZMod.toAddCircle j) := splitRoots_left ..
example (j : ZMod 3) : (roots (.inr j)).val = Sum.inr (ZMod.toAddCircle j) := splitRoots_right ..

private lemma advance_left (k : ℕ) (j : ZMod 2) :
    turn^[k] (roots (.inl j)) = roots (.inl (j + k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih]
    apply (split_step 2 3 (.inl (j+k))).trans
    simp [roots, Nat.cast_succ, add_assoc]
    rfl

private lemma advance_right (k : ℕ) (j : ZMod 3) :
    turn^[k] (roots (.inr j)) = roots (.inr (j + k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih]
    apply (split_step 2 3 (.inr (j+k))).trans
    simp [roots, Nat.cast_succ, add_assoc]
    rfl

example (k : ℕ) (j : ZMod 2) : IsPeriodicPt turn k (roots (.inl j)) ↔ 2 ∣ k := by
  change turn^[k] (roots (.inl j)) = roots (.inl j) ↔ _
  rw [advance_left, roots.injective.eq_iff, Sum.inl.injEq, add_eq_left, ZMod.natCast_eq_zero_iff]

example (k : ℕ) (j : ZMod 3) : IsPeriodicPt turn k (roots (.inr j)) ↔ 3 ∣ k := by
  change turn^[k] (roots (.inr j)) = roots (.inr j) ↔ _
  rw [advance_right, roots.injective.eq_iff, Sum.inr.injEq, add_eq_left, ZMod.natCast_eq_zero_iff]

-- The cycle sum is 3 + (-2) = 1. Weighting by cycle lengths would give 2*3 + 3*(-2) = 0.
example : winding (splitNorm 2 3 (scale 3) (scale (-2))) (AddCircle.zsmulLoop 1 0 1) = 1 := by
  rw [split_winding, degree, degree]
  decide

example : ¬ ∃ L : C(UnitAddCircle, ℝ),
    ∀ x, (L x : UnitAddCircle) = splitNorm 2 3 (scale 3) (scale (-2)) x := by
  rw [split_lift_iff, degree, degree]
  decide

-- Feed that actual cover to the general cycle formula, without a choice of enumeration.
private def signedPhase : C(UnitAddCircle ⊕ UnitAddCircle, UnitAddCircle) :=
  ⟨Sum.elim (scale 3) (scale (-2)), continuous_sum_dom.mpr ⟨(scale 3).continuous,
    (scale (-2)).continuous⟩⟩

example : (∑ᶠ q : MulAction.orbitRel.Quotient (Subgroup.zpowers turn) (splitPower 2 3 ⁻¹' {0}),
    winding signedPhase (closedLift (split_cover 2 3) (AddCircle.zsmulLoop 1 0 1) q.out)) = 1 := by
  let _ := split_finite 2 3
  have eq : norm (split_cover 2 3) signedPhase = splitNorm 2 3 (scale 3) (scale (-2)) := rfl
  have H := cycle_formula (split_cover 2 3) (AddCircle.zsmulLoop 1 0 1) signedPhase
  refine H.symm.trans ?_
  rw [eq, split_winding, degree, degree]; decide

-- The norm can have a real lift even if neither of the two upstairs phases does.
example : ∃ L : C(UnitAddCircle, ℝ),
    ∀ x, (L x : UnitAddCircle) = splitNorm 2 3 (scale 3) (scale (-3)) x := by
  rw [split_lift_iff, degree, degree]
  decide

-- Singleton cycles and empty fibres are allowed.
example (f : C(UnitAddCircle, UnitAddCircle)) : powerNorm 1 f = f := by
  ext x
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) x
  simpa using power_samples 1 f u

example (f : C(Empty, UnitAddCircle)) (p : Empty → UnitAddCircle) (b : UnitAddCircle) :
    norm (IsCoveringMap.of_isEmpty (f := p)) f b = 0 := by
  let _ := Fintype.ofFinite (p ⁻¹' {b})
  simp [norm_value, finsum_eq_sum_of_fintype]

end CircleNormTest
