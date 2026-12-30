/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.NondetTimeHierarchy
import CSLibExt.Complexity.KeyTheorems.NondetTimeHierarchy.Internal.Separation

namespace CSLibExtTest.Complexity.KeyTheorems.NondetTimeHierarchy

open Cslib.Complexity.Classes
open Cslib.Complexity.NondetTimeHierarchy.Internal
open MetaMathlibExt.Complexity.KeyTheorems.NondetTimeHierarchy

-- Linear nondeterministic time is strictly contained in quadratic nondeterministic time.
example : NTIME (fun n => n) ⊂ NTIME (fun n => n ^ 2) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro L ⟨c₁, c₂, k, State, hState, M, hM⟩
    refine ⟨c₁, c₂, k, State, hState, M, fun x p hp => hM.1 x p (le_trans ?_ hp), hM.2⟩
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero _)) _
  · obtain ⟨L, hL, hL'⟩ := nondet_time_hierarchy
    exact hL' (h hL)

-- Cells of a tape given relative to its head, inside and outside the two lists.
example : tp [1, 4] [2, 3] (-2) = 4 ∧ tp [1, 4] [2, 3] 1 = 3 ∧ tp [1, 4] [2, 3] 2 = 0 ∧
    tp [1, 4] [2, 3] (-3) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

-- Writing a cell and then moving the head, also past the end of the lists.
example : put (7, 1) (tp [1] [2, 3]) = tp [7, 1] [3] := put_right _ _ _

example : put (7, 1) (tp [1] []) = tp [7, 1] [] := put_right _ _ _

example : put (7, -1) (tl [2, 1] [3]) = tl [1] [7, 3] := put_tl_left _ _ _

-- A row fits when every tile reads what the tiles before it have left on the tape.
example : Fits [(none, some true, 1), (none, none, -1), (some true, some false, 0)]
    fun _ => none := by
  simp [Fits, put]

example : ¬ Fits [(none, some true, 1), (some true, none, 0)] fun _ => none := by
  simp [Fits, put]

-- Executing two letters on one tape; the second one has a guard that can fail.
example : (exec [on () fun y : ℕ => some (y + 1, 1),
    on () fun y => if y = 5 then some (y, -1) else none] fun _ => tp [] [0, 5]).map (· ()) =
      some (tl [1] [5]) := by
  simp [exec, fire_on, put_tp_left]

example : exec [on () fun y : ℕ => some (y + 1, 1),
    on () fun y => if y = 5 then some (y, -1) else none] (fun _ => tp [] [0, 6]) = none := by
  simp [exec, fire_on]

-- Rewinding one of two tapes.
example (s : Store (Fin 2) ℕ) (hs : s 0 = tl [2, 1] [3]) :
    Det (rewind 0) 3 s (Function.update s 0 (tp [] [1, 2, 3])) :=
  det_rewind hs (by simp)

-- Unary codes, and the number of steps of the clock.
example : uno 2 = [true, true, false] := rfl

example : clockBound 3 = 15 := rfl

-- Reading a column off a description that is followed by ones.
example (n : ℕ) : ∃ k, HasCol (ltrs (colLtrs true [(none, none, 0)]) ++ List.replicate n true) true
    [(none, none, 0)] k :=
  ⟨_, [], _, rfl, rfl⟩

end CSLibExtTest.Complexity.KeyTheorems.NondetTimeHierarchy
