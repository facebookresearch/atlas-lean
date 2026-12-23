/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Final

/-!
# Tests for the pair stage of the grid-matrix emitter

Small evaluations of the item reader, the coordinate comparison and the pair stage, including a
clamped descriptor and a malformed tail, and the polynomial-time statement at its type.
-/

@[expose] public section

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete
open MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid

/-! ### Comparisons -/

example : cmpCoord 3 1 = .lt := rfl
example : cmpCoord 3 3 = .eq := rfl
example : cmpCoord 3 4 = .succ := rfl
example : cmpCoord 3 5 = .gt := rfl

/-! ### Reading items -/

example : parseItems 5 (itemsBits [(1, 2, 0, 3), (0, 0, 1, 1)]) = [(1, 2, 0, 3), (0, 0, 1, 1)] :=
  rfl

/-- A descriptor above the bound is clamped. -/
example : parseItems 1 (itemsBits [(3, 0, 0, 0)]) = [(1, 0, 0, 0)] := rfl

/-- A truncated item reads its missing blocks as zero. -/
example : parseItems 4 [true, true, false, true] = [(2, 1, 0, 0)] := rfl

example : parseItems 4 [] = [] := rfl

/-! ### The pair stage -/

/-- Rule: the descriptors agree. Two items give the count `11 0` and four pair bits. -/
example : pairStage (fun d e _ _ _ => d == e) [(1, 0, 0, 0), (2, 0, 0, 0)] =
    [true, true, false, true, false, false, true] := rfl

/-- Rule: the row coordinate of the second item is the successor of the first. -/
example : pairBits (fun _ _ c _ _ => c == .succ) [(0, 0, 0, 0), (0, 1, 0, 0), (0, 3, 0, 0)] =
    [false, true, false, false, false, false, false, false, false] := rfl

example (f : ℕ → ℕ → Cmp → Cmp → Cmp → Bool) (D : ℕ) :
    IsPolyTime fun x => pairStage f (parseItems D x) :=
  PairMachine.isPolyTime_pairStage f
