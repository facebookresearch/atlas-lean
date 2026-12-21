/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.Perm.Cycle.BlockInterchange

set_option autoImplicit false

open Equiv Equiv.Perm

namespace Equiv.Perm.CycleSplice

-- The shared cut in an adjacent exchange is not discarded or reversed.
example : (exchangedWord [0, 1, 2, 3] 0 2 2 3 : List ℕ) = [0, 3, 1, 2] := rfl

example : ([0, 3, 1, 2] : List ℕ).formPerm =
    ([0, 1, 2, 3] : List ℕ).formPerm * swap 0 2 * swap 2 3 := by
  have he : (exchangedWord [0, 1, 2, 3] 0 2 2 3 : List ℕ) = [0, 3, 1, 2] := rfl
  rw [← he]
  simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using
    indexedExchange_formPerm ([0, 1, 2, 3] : List ℕ) (by decide)
      (a := ⟨0, by decide⟩) (b := ⟨2, by decide⟩)
      (c := ⟨2, by decide⟩) (d := ⟨3, by decide⟩) (by decide) (by decide) (by decide)

-- A transposition of a two-letter alphabet has exactly one unit of deficiency.
example : deficiency (swap (0 : Fin 2) 1) = 1 := by
  have h := deficiency_right_swap_le (swap (0 : Fin 2) 1) 0 1
  rw [swap_mul_self, (deficiency_eq_zero_iff _).2 rfl, Nat.zero_add] at h
  have hn : deficiency (swap (0 : Fin 2) 1) ≠ 0 := by
    intro h0
    have hp := (deficiency_eq_zero_iff _).1 h0
    have he := congrArg (fun p : Perm (Fin 2) => p 0) hp
    exact (by decide : (1 : Fin 2) ≠ 0) (by simpa only [swap_apply_left, Perm.one_apply] using he)
  omega

end Equiv.Perm.CycleSplice
