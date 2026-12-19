/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Maximizer
import Mathlib.Tactic.NormNum

/-! # Tests for single-buyer raise-chop box invariants and raise-or-tail dichotomy

Checks `raiseChop_values` and `raiseChop_null` on the symmetric tent curve `min q (1 - q)` at
`a = 1 / 2`, and guards with `#guard_msgs` that the main theorems across `ChopSingleShape`,
`CaseSplit`, and `Maximizer` depend only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.SharpAnonymousPricing.Maximizer

open Set
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

private def tentHalf (q : ℝ) : ℝ := min q (1 - q)

private lemma tentHalf_shape : Lemma2Shape tentHalf (1 / 2) where
  concave := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [tentHalf, smul_eq_mul]
    exact le_min (by nlinarith [min_le_left x (1 - x), min_le_left y (1 - y)])
      (by nlinarith [min_le_right x (1 - x), min_le_right y (1 - y)])
  cont := by
    change ContinuousOn (fun q : ℝ => min q (1 - q)) (Icc 0 1)
    fun_prop
  zero_nonneg := by norm_num [tentHalf]
  pos := by norm_num
  lt_one := by norm_num
  mono := fun x hx y hy hxy => by
    have hx' : tentHalf x = x := min_eq_left (by linarith [hx.2])
    have hy' : tentHalf y = y := min_eq_left (by linarith [hy.2])
    linarith
  lin := fun q hq => by
    have hq' : tentHalf q = 1 - q := min_eq_right (by linarith [hq.1])
    have ha' : tentHalf (1 / 2) = 1 / 2 := by norm_num [tentHalf]
    rw [hq', ha']; ring

private theorem tentHalf_raiseChop_values :
    hullChop tentHalf (1 / 2) (1 / 4) (1 / 8) 0 = 1 / 8 ∧
      hullChop tentHalf (1 / 2) (1 / 4) (1 / 8) (1 / 2) = 3 / 8 := by
  have h := raiseChop_values tentHalf_shape (c := 1 / 4) (d := 1 / 8)
    (by norm_num [tentHalf]) (by norm_num [tentHalf]) (by norm_num)
  norm_num [tentHalf] at h
  exact h

private theorem tentHalf_raiseChop_null :
    hullChop tentHalf (1 / 2) (tentHalf (1 / 2)) (tentHalf (1 / 2)) (1 / 4) = 0 :=
  raiseChop_null tentHalf_shape ⟨by norm_num, by norm_num⟩

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.lemma2Shape_raiseChop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lemma2Shape_raiseChop

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.raise_or_tailForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms raise_or_tailForm

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.raiseChop_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms raiseChop_values

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.add_le_peak_of_le_endpoint_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms add_le_peak_of_le_endpoint_diff

end MathlibExtTest.GameTheory.MechanismDesign.SharpAnonymousPricing.Maximizer
