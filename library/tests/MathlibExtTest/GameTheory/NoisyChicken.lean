/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.NoisyChicken
import Mathlib.Tactic

open Convexity Set MathlibExt.GameTheory
open LemkeHowsonWanted TwoByTwo NoisyChicken

namespace MathlibExtTest.GameTheory.NoisyChicken

private noncomputable def mix (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := firstProbEquiv.symm ⟨s, hs⟩
private theorem wt (s : ℝ) (hs) : (mix s hs).weights 0 = s := by simp [mix]

-- The symmetric interior equilibrium uses two thirds intended but only one half realized.
example : let x := mix (2 / 3) (by constructor <;> norm_num)
    IsBimatrixNash (intended 2 (1 / 4)) (Function.swap (intended 2 (1 / 4))) x x ∧
    (1 - (1 / 4 : ℝ)) * x.weights 0 = 1 / 2 ∧ bilinPayoff (intended 2 (1 / 4)) x x = 0 := by
  intro x
  have h := (nash_iff 2 (1 / 4) (by norm_num) (by constructor <;> norm_num) x x).mpr
    (by norm_num [x, wt])
  exact ⟨h, by norm_num [x, wt], by rw [((symmetric_payoff _ _ (by norm_num)
    (by constructor <;> norm_num)).2 x h).1]; norm_num [symmetricReturn]⟩

-- At the upper boundary one player may genuinely mix; just above it this ceases to work.
example : let x := mix 1 (by constructor <;> norm_num)
    let y := mix (2 / 5) (by constructor <;> norm_num)
    IsBimatrixNash (intended 4 (1 / 4)) (Function.swap (intended 4 (1 / 4))) x y ∧
      ¬ IsBimatrixNash (intended 5 (1 / 4)) (Function.swap (intended 5 (1 / 4))) x y := by
  intro x y
  have h (M : ℝ) (hm : 0 ≤ M) := nash_iff M (1 / 4) hm (by constructor <;> norm_num) x y
  exact ⟨(h 4 (by norm_num)).mpr (by norm_num [x, wt]),
    mt (h 5 (by norm_num)).mp (by norm_num [x, y, wt])⟩

-- At the lower boundary, an intended drive with certainty is enough on just one side.
example (x : StdSimplex ℝ (Fin 2)) : let y := mix 0 (by constructor <;> norm_num)
    IsBimatrixNash (intended 1 (2 / 7)) (Function.swap (intended 1 (2 / 7))) x y := by
  intro y; apply (nash_iff _ _ (by norm_num) (by constructor <;> norm_num) x y).mpr
  norm_num [y, wt]

example (x y : StdSimplex ℝ (Fin 2)) :
    IsBimatrixNash (intended 7 1) (Function.swap (intended 7 1)) x y :=
  (nash_iff 7 1 (by norm_num) (by constructor <;> norm_num) ..).mpr (by simp)

-- With fixed error rate one quarter, increasing the cost first helps, then hurts.
example : symmetricReturn 3 (1 / 4) = 1 / 3 ∧ symmetricReturn 4 (1 / 4) = 1 / 2 ∧
    symmetricReturn 6 (1 / 4) = 3 / 8 ∧ symmetricReturn 6 0 = 2 / 3 := by norm_num [symmetricReturn]

#print axioms MathlibExt.GameTheory.NoisyChicken.nash_iff
#print axioms MathlibExt.GameTheory.NoisyChicken.symmetric_payoff
#print axioms MathlibExt.GameTheory.NoisyChicken.penalty_comparison

end MathlibExtTest.GameTheory.NoisyChicken
