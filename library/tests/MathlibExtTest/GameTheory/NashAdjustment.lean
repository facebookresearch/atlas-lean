/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NashAdjustment
import MathlibExt.GameTheory.MixedPayoffComputations
import Mathlib.Tactic

open MathlibExt.GameTheory Convexity MixedNashExistence NashAdjustment

-- The lone player gets three for switching to true and zero otherwise. The adjusted
-- strategy puts 3/4 on true, so the unilateral expected payoff rises by 9/4.
private def util (_ : Unit) (s : Unit → Bool) : ℝ := if s () then 3 else 0
private noncomputable def p (_ : Unit) : StdSimplex ℝ Bool := StdSimplex.single false

private lemma pure_alt (a : Bool) : pureExpectedPayoff util p () a = if a then 3 else 0 := by
  have eq : Function.update p () (StdSimplex.single a) = fun _ => StdSimplex.single a := by
    funext i; cases i; simp
  rw [pureExpectedPayoff, eq, expectedPayoff_single]; rfl

example : expectedPayoff util (Function.update p () (adjusted util p ())) () -
    expectedPayoff util p () = 9/4 := by
  rw [adjustment_payoff_gain]
  have val : expectedPayoff util p () = 0 := expectedPayoff_single util (fun _ => false) ()
  norm_num [excess, pure_alt, val, Fintype.sum_bool]
