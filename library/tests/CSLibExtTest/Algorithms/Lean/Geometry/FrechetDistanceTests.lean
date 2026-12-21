/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.FrechetDistance
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for continuous Fréchet distance

The zero curve and a tent have the same endpoint values but a maximum separation at the
midpoint. Traversing the same segment with two different clocks distinguishes the
Fréchet distance from the uniform distance at identical parameters.
-/

namespace Cslib.Algorithms.Lean.Geometry

open unitInterval

private def flat : C(I, ℝ) := ContinuousMap.const I 0

private noncomputable def tent : C(I, ℝ) :=
  ⟨fun t => min (t : ℝ) (1 - (t : ℝ)),
    continuous_subtype_val.min (continuous_const.sub continuous_subtype_val)⟩

private theorem tent_nonneg (t : I) : 0 ≤ tent t :=
  le_min t.2.1 (sub_nonneg.mpr t.2.2)

private theorem tent_le_half (t : I) : tent t ≤ 1 / 2 := by
  change min (t : ℝ) (1 - (t : ℝ)) ≤ 1 / 2
  rcases le_total (t : ℝ) (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

private theorem flat_tent_leash (f g : CurveReparameterization) :
    frechetLeashLength flat tent f g = 1 / 2 := by
  refine le_antisymm ((frechetLeashLength_le_iff flat tent f g _).mpr ?_) ?_
  · intro t
    change dist 0 (tent (g.toContinuousMap t)) ≤ _
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (tent_nonneg _)]
    exact tent_le_half _
  · let mid : I := ⟨1 / 2, by norm_num [Set.mem_Icc]⟩
    obtain ⟨t, ht⟩ := g.bijective.surjective mid
    have h := (frechetLeashLength_le_iff flat tent f g _).mp le_rfl t
    rw [ht] at h
    change dist (0 : ℝ) (min (1 / 2) (1 - 1 / 2)) ≤ frechetLeashLength flat tent f g at h
    norm_num [Real.dist_eq] at h
    exact h

example : continuousFrechetDistance flat tent = 1 / 2 := by
  refine le_antisymm ?_ (le_continuousFrechetDistance flat tent _ fun f g =>
    (flat_tent_leash f g).ge)
  simpa only [flat_tent_leash] using
    continuousFrechetDistance_le flat tent CurveReparameterization.id CurveReparameterization.id

private noncomputable def segment : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

private noncomputable def squareSegment : C(I, ℝ) :=
  ⟨fun t => (t : ℝ) ^ 2, continuous_subtype_val.pow 2⟩

private noncomputable def squareClockMap : C(I, I) :=
  ⟨fun t => ⟨(t : ℝ) ^ 2, sq_nonneg _, by
      have ht := t.2.2
      nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr ht)]⟩,
    (continuous_subtype_val.pow 2).subtype_mk _⟩

private noncomputable def squareClock : CurveReparameterization where
  toContinuousMap := squareClockMap
  bijective := by
    constructor
    · intro a b h
      apply Subtype.ext
      have hs : (a : ℝ) ^ 2 = (b : ℝ) ^ 2 := congrArg (fun v : I => (v : ℝ)) h
      apply (mul_self_inj_of_nonneg a.2.1 b.2.1).mp
      simpa only [pow_two] using hs
    · intro t
      let rt : I := ⟨Real.sqrt (t : ℝ), Real.sqrt_nonneg _, by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt t.2.2⟩
      exact ⟨rt, Subtype.ext (Real.sq_sqrt t.2.1)⟩
  map_zero := by
    apply Subtype.ext
    change (0 : ℝ) ^ 2 = 0
    norm_num
  map_one := by
    apply Subtype.ext
    change (1 : ℝ) ^ 2 = 1
    norm_num

-- At equal parameters the curves have positive separation, but the square clock aligns them.
example : (1 / 4 : ℝ) ≤
    frechetLeashLength segment squareSegment
      CurveReparameterization.id CurveReparameterization.id := by
  let mid : I := ⟨1 / 2, by norm_num [Set.mem_Icc]⟩
  have h := (frechetLeashLength_le_iff segment squareSegment CurveReparameterization.id
    CurveReparameterization.id _).mp le_rfl mid
  simp only [CurveReparameterization.id_apply] at h
  change dist (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 2) ≤ _ at h
  norm_num [Real.dist_eq] at h
  exact h

example : continuousFrechetDistance segment squareSegment = 0 := by
  apply le_antisymm
  · refine (continuousFrechetDistance_le segment squareSegment squareClock
      CurveReparameterization.id).trans ?_
    apply (frechetLeashLength_le_iff segment squareSegment squareClock
      CurveReparameterization.id 0).mpr
    intro t
    rw [CurveReparameterization.id_apply]
    change dist ((t : ℝ) ^ 2) ((t : ℝ) ^ 2) ≤ 0
    simp
  · apply le_continuousFrechetDistance
    intro f g
    exact dist_nonneg.trans ((frechetLeashLength_le_iff segment squareSegment f g _).mp le_rfl 0)

end Cslib.Algorithms.Lean.Geometry
