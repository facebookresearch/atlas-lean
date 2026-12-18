/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BalancedSeatReversal
import Mathlib.Tactic

/-!
# Maximize the chance of reversing every seat pair in an independent second assignment

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169.
-/

namespace BalancedSeatReversalTest
open MathlibExt.Probability.BalancedSeatReversal

private def fields (i : Bool × Bool) : ℝ := if i.1 then 1 else -1

private noncomputable def chance (f : Bool × Bool → ℝ) :=
  (∑ σ : Equiv.Perm (Bool × Bool), weight f σ * weight f (σ*switches (fun _ ↦ true))) /
    (∑ σ : Equiv.Perm (Bool × Bool), weight f σ)^2

-- The two pairs have opposite fields. Changing only their orientation raises the
-- probability of a complete reversal; every individual magnitude is still one.
example : chance fields < chance (fun i ↦ |fields i|) := by
  obtain ⟨le, eq⟩ := extremum fields
  apply lt_of_le_of_ne le
  intro e
  rcases eq.mp e with h | h
  · have z := h (false,true); norm_num [fields] at z
  · have z := h (true,false); norm_num [fields] at z

end BalancedSeatReversalTest
