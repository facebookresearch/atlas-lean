/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Strings.AdjacentSwapDistance

/-! Repeated-letter witnesses, nonstable alignments, and incompatible or invalid edits. -/

namespace Cslib.Algorithms.Lean.WordSwap.Tests

-- Cicirello, §3.3, pp. 7–8: letters a,b,c,d are encoded as 0,1,2,3.
private def source : List ℕ := [0,1,0,2,0,3,0]
private def dest : List ℕ := [1,2,0,0,0,0,3]

example : targetPositions source dest = [2,0,3,1,4,6,5] ∧
    shortestScript? source dest = some [0,2,1,5] ∧ replay source [0,2,1,5] = some dest := by
  decide

-- This uses the theorem comparing against *all* scripts, not just the displayed four swaps.
example : IsLeast {k : ℕ | ∃ s, replay source s = some dest ∧ s.length = k} 4 :=
  (distance_eq_some_iff source dest 4).mp (by decide)

-- AAB to BAA: reversing the labels on the two As adds an inversion.
private def letter (n : ℕ) := if n = 2 then 1 else 0

example : targetPositions [0,0,1] [1,0,0] = [1,2,0] ∧ distance? [0,0,1] [1,0,0] = some 2 ∧
    [0,1,2].map letter = [0,0,1] ∧ [2,1,0].map letter = [1,0,0] ∧
    List.inversionCount ([0,1,2].map ([2,1,0] : List ℕ).idxOf) = 3 := by decide

-- A transposition of the endpoints would reverse 012 in one step. Adjacent swaps need three.
example : distance? [0,1,2] [2,1,0] = some 3 ∧ replay [0,1,2] [1,0,1] = some [2,1,0] := by
  decide

-- Swapping equal adjacent letters costs one but leaves the word unchanged. The empty
-- script is optimal in that case. Out-of-bounds steps really fail.
example : replay [7,7] [0] = some [7,7] ∧ shortestScript? [7,7] [7,7] = some [] ∧
    distance? ([] : List ℕ) [] = some 0 ∧ replay [7,7] [1] = none ∧ replay [2] [0] = none := by
  decide

-- Same length is not the same multiset. Neither returning zero nor returning a partial
-- alignment is correct, and no other legal script can succeed.
example : shortestScript? [0,0,1] [0,1,1] = none ∧ distance? [0,0,1] [0,1,1] = none ∧
    ¬ ∃ s, replay [0,0,1] s = some [0,1,1] :=
  ⟨by decide, by decide, (distance_none_iff [0,0,1] [0,1,1]).1.mp (by decide)⟩

end Cslib.Algorithms.Lean.WordSwap.Tests
