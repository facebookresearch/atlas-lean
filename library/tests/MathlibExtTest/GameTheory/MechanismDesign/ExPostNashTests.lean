/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExPostNash
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.ExPostNash

open MathlibExt.GameTheory.MechanismDesign

private def coordination (x : Bool → Bool) : Bool := x false == x true

private def coordinationUtility (_ _ : Bool) (agree : Bool) : ℝ := if agree then 1 else 0

private def bothFalse (_ _ : Bool) : Bool := false

-- The prescribed strategies always coordinate, so any unilateral deviation can only hurt.
example : IsExPostNash coordinationUtility coordination bothFalse := by
  rw [isExPostNash_iff]
  intro θ i a
  cases i <;> cases a <;> norm_num [coordination, coordinationUtility, bothFalse, Function.update]

-- An action profile off the strategy path still matters to dominance.
example : ¬ IsDominantStrategyProfile coordinationUtility coordination bothFalse := by
  intro hs
  have h := hs false false (fun _ ↦ true) true
  norm_num [coordination, coordinationUtility, bothFalse, Function.update] at h

-- The identity type-to-action strategy fails at a profile with disagreeing types.
example : ¬ IsExPostNash coordinationUtility coordination (fun _ t ↦ t) := by
  intro hs
  have h := isExPostNash_iff.mp hs (fun i ↦ i) false true
  norm_num [coordination, coordinationUtility, Function.update] at h

private def chargedOutcome (x : Unit → Bool) : Unit × (Unit → ℝ) :=
  ((), fun _ ↦ if x () then 1 else 0)

private noncomputable def utility (i : Unit) (t : Bool) (out : Unit × (Unit → ℝ)) : ℝ :=
  (if t then 1 else 0) - out.2 i

-- Both truthful reports have utility zero, but the high type gains by paying less.
-- Evaluating the deviating outcome at the reported type would miss that gain.
example : ¬ IsExPostNash utility chargedOutcome (fun _ t ↦ t) := by
  intro hs
  have h := isExPostNash_iff.mp hs (fun _ ↦ true) () false
  norm_num [utility, chargedOutcome, Function.update] at h

example : IsExPostNash utility chargedOutcome (fun _ _ ↦ false) := by
  rw [isExPostNash_iff]
  intro θ i a
  cases i
  cases ht : θ () <;> cases a <;>
    norm_num [utility, chargedOutcome, Function.update, ht]

end MathlibExtTest.GameTheory.MechanismDesign.ExPostNash
