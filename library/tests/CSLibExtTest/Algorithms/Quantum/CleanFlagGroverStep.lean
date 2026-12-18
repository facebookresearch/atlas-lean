/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Quantum.CleanFlagGroverStep

/-! # The literal sign and the returned ancilla -/

namespace CSLibExtTest.CleanFlagGrover

open Cslib.CleanFlag

private abbrev B := Fin 2 → ZMod 2

-- Uniform unit input on four indices, marking only zero. One literal round gives minus the
-- marked ket, not plus the marked ket, with no amplitude remaining on the flag-one slice.
example (x : B) (b : Bool) :
    Cslib.CleanFlag.round (fun z : B => decide (z = 0))
      (fun p => if p.2 then 0 else (1/2 : ℂ)) (x,b) =
        if b = false ∧ x = 0 then -1 else 0 := by
  have h := clean_round (fun z : B => decide (z = 0)) (fun _ => (1/2 : ℂ)) x b
  rw [h]
  simp only [decide_eq_true_eq]
  have hw (z : B) : (if z = 0 then -(1/2 : ℂ) else 1/2) = 1/2 - (if z = 0 then 1 else 0) := by
    split_ifs <;> norm_num
  have hs : (∑ z : B, if z = 0 then -(1/2 : ℂ) else 1/2) = 1 := by
    simp only [hw, Finset.sum_sub_distrib]
    norm_num [B, Fintype.card_fun, ZMod.card]
  rw [hs]
  cases b <;> by_cases hx : x = 0 <;> norm_num [hx]

-- Preloading the flag in one instead of zero reverses the phase condition. The flag is
-- still restored, including for a complex input with data/flag correlations.
example (v : Bool × Bool → ℂ) : mark id v (true,false) = -v (true,false) ∧
    mark id v (true,true) = v (true,true) ∧ mark id v (false,true) = -v (false,true) := by
  simp [mark_apply]

end CSLibExtTest.CleanFlagGrover
