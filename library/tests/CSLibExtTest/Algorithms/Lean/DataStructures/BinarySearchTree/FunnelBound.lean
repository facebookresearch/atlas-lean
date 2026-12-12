/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.FunnelBound

/-! Tests for Wilber's funnel bound: the last-access lookup, the empty funnel at the first
access, alternation counts on explicit side lists, and the bound on short sequences. -/

namespace CslibTest.Algorithms.Lean.BinarySearchTree.FunnelBound

open Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- In `[0, 1, 0]` the last access of key `0` before time `2` is time `0`. -/
theorem lastAccess_example :
    lastAccessBefore ([0, 1, 0] : List (Fin 3)) 0 2 = some 0 := by
  decide

/-- Nothing is accessed before the first access, so its funnel order is empty. -/
theorem funnelOrder_first (requests : List (Fin 3)) : funnelOrder requests 0 = [] :=
  funnelOrder_zero requests

/-- A constant side list has no alternations. -/
theorem alternations_const : alternationCount [true, true, true] = 0 :=
  alternationCount_eq_zero_of_const _ true (by simp)

/-- A strictly alternating list of four sides has three alternations. -/
theorem alternations_four : alternationCount [true, false, true, false] = 3 := by
  decide

/-- One alternation in the middle of a run. -/
theorem alternations_one : alternationCount [false, false, true, true] = 1 := by
  decide

/-- The alternation count never exceeds one less than the length. -/
theorem alternations_bound (l : List Bool) : alternationCount l + 1 ≤ max 1 l.length :=
  alternationCount_le l

/-- The empty access sequence has funnel bound `0`. -/
theorem bound_nil : funnelBound ([] : List (Fin 3)) = 0 := funnelBound_nil

/-- A single access has funnel bound `0`. -/
theorem bound_one : funnelBound [(1 : Fin 3)] = 0 := funnelBound_singleton 1

/-! ### A hand-computed example

Access `X = (0, 2, 1)` on three keys, with times `0, 1, 2`.

* `t = 0`: nothing was accessed earlier, so the funnel is empty and `κ 0 = 0`.
* `t = 1`, current key `2`: key `0` was last accessed at time `0`, and there is no time
  strictly between `0` and `1`, so `0` is in the funnel. Sides: `0 < 2`, so one `false`;
  `κ 1 = 0`.
* `t = 2`, current key `1`: key `0` (last access `0`) is in the funnel, because the only
  intervening access is key `2` at time `1`, and `2 ∉ [0, 1]`; key `2` (last access `1`) is
  in the funnel, because no time lies strictly between `1` and `2`. In `τ` order the funnel
  is `[0, 2]`, with sides `[false, true]` — one alternation, so `κ 2 = 1`.

Hence `W2(X) = 0 + 0 + 1 = 1`. -/

/-- The funnel at the last access is `{0, 2}`, in that `τ` order. -/
theorem funnelOrder_example : funnelOrder ([0, 2, 1] : List (Fin 3)) 2 = [0, 2] := by
  decide

/-- Its sides against the current key `1` are one below then one above. -/
theorem funnelSides_example :
    funnelSides ([0, 2, 1] : List (Fin 3)) 2 1 = [false, true] := by
  decide

/-- So the access at time `2` contributes one alternation. -/
theorem kappa_example : funnelAlternations ([0, 2, 1] : List (Fin 3)) 2 = 1 := by
  decide

/-- The earlier accesses contribute nothing. -/
theorem kappa_earlier :
    funnelAlternations ([0, 2, 1] : List (Fin 3)) 0 = 0 ∧
      funnelAlternations ([0, 2, 1] : List (Fin 3)) 1 = 0 := by
  constructor <;> decide

/-- The whole sequence has funnel bound `1`. -/
theorem funnelBound_example : funnelBound ([0, 2, 1] : List (Fin 3)) = 1 := by
  decide

/-- The accessed key is never in its own funnel. -/
theorem self_not_in_funnel (requests : List (Fin 3)) (t : ℕ) (x : Fin 3)
    (hx : requests[t]? = some x) : x ∉ funnel requests t :=
  notMem_funnel_self hx

end CslibTest.Algorithms.Lean.BinarySearchTree.FunnelBound
