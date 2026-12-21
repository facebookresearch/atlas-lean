/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ContinuousOffspring
import Mathlib.Tactic.NormNum

/-!
# Tests for continuous offspring production

These examples cover a dormant channel, the geometric count distribution, and the zero,
critical and supercritical cases of single-type extinction.
-/

open MathlibExt.Probability.MultitypeGaltonWatson
open MathlibExt.Biology.Epidemiology.ContinuousOffspring

-- At a zero birth rate the reciprocal convention for reals must not change extinction.
example : extinctionProb (fun _ : Unit => offspringLawOfClocks 1 (fun _ => 0)) () = 1 := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := offspringGeneratingFunction
    (r := fun _ _ : Unit => 0) one_pos (fun _ _ => le_rfl)
  exact ((h inferInstance ()).2.2.1 (by norm_num)).1

example : extinctionProb (fun _ : Unit => offspringLawOfClocks 2 (fun _ => 2)) () = 1 := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := offspringGeneratingFunction
    (r := fun _ _ : Unit => 2) (γ := 2) (by norm_num) (by intros; norm_num)
  simpa using ((h inferInstance ()).2.2.2 (by norm_num)).1

example : 1 - extinctionProb (fun _ : Unit => offspringLawOfClocks 1 (fun _ => 3)) () = 2 / 3 := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := offspringGeneratingFunction
    (r := fun _ _ : Unit => 3) one_pos (by intros; norm_num)
  rw [((h inferInstance ()).2.2.2 (by norm_num)).2]
  norm_num

-- One active birth clock of rate two, one inactive channel and recovery of rate one.
example : genFun (fun _ : Bool => offspringLawOfClocks 1 (fun j => if j then 2 else 0))
    (fun j => if j then 1 / 2 else 1) false = 1 / 2 := by
  obtain ⟨-, h, -⟩ := offspringGeneratingFunction
    (r := fun _ j : Bool => if j then 2 else 0) one_pos (by intro i j; cases j <;> norm_num)
  have hs : (fun j : Bool => if j then (1 : ℝ) / 2 else 1) ∈ Set.Icc 0 1 := by
    constructor <;> intro j <;> cases j <;> norm_num
  rw [(h _ hs false).1]
  norm_num [Fintype.sum_bool]

example : offspringLawOfClocks 1 (fun _ : Unit => 1) {x | ∑ j, x j = 2} =
    ENNReal.ofReal (1 / 8) := by
  obtain ⟨-, -, -, -, h, -⟩ := offspringGeneratingFunction
    (r := fun _ _ : Unit => 1) one_pos (fun _ _ => zero_le_one)
  rw [h () 2]
  norm_num

#print axioms offspringLawOfClocks
#print axioms offspringGeneratingFunction
