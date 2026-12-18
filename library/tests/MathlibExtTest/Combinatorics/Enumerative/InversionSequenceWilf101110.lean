/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.InversionSequenceWilf101110

/-!
# Finite checks for the exchange of 101 and 110

Enumerate bounded words directly, independently of the block decomposition. For each
three-position subsequence, compare all three pairs of letters with the pattern.
-/

namespace MetaMathlibExt
namespace InversionSequenceWilf101110Test

private def words : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun w => (List.range (n + 1)).map fun x => w ++ [x]

private def signature (x y z : ℕ) := (compare x y, compare x z, compare y z)

private def pairsOK (P : ℕ → ℕ → Bool) : List ℕ → Bool
  | [] => true
  | y :: ys => ys.all (P y) && pairsOK P ys

private def avoids (ps : List (ℕ × ℕ × ℕ)) : List ℕ → Bool
  | [] => true
  | x :: xs => (pairsOK (fun y z => !(ps.any fun (a, b, c) =>
      signature a b c == signature x y z)) xs) && avoids ps xs

private def family (common swap : ℕ × ℕ × ℕ) :=
  [common, swap, (1, 2, 0), (2, 0, 1), (2, 1, 0)]

private def counts (common : ℕ × ℕ × ℕ) (n : ℕ) : ℕ × ℕ :=
  let ws := words n
  (ws.countP (avoids (family common (1, 0, 1))), ws.countP (avoids (family common (1, 1, 0))))

-- The leading 2 has two lower letters, both 1. Reversal moves them across the extra 2.
example : avoids (family (0, 1, 0) (1, 0, 1)) [0, 0, 2, 2, 1, 1] = true := by decide
example : avoids (family (0, 1, 0) (1, 1, 0)) [0, 0, 2, 2, 1, 1] = false := by decide
example : avoids (family (0, 1, 0) (1, 0, 1)) [0, 0, 2, 1, 1, 2] = false := by decide
example : avoids (family (0, 1, 0) (1, 1, 0)) [0, 0, 2, 1, 1, 2] = true := by decide

/-- info: [(1, 1), (1, 1), (2, 2), (5, 5), (15, 15), (51, 51), (188, 188), (733, 733)] -/
#guard_msgs in
#eval (List.range 8).map (counts (0, 1, 0))

-- The second family printed in the paper is not covered by the theorem.
/-- info: (79, 81) -/
#guard_msgs in
#eval counts (1, 0, 0) 5

example (n : ℕ) :
    invSeqAvoidCount ({![0, 1, 0], ![1, 0, 1], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]}
      : Set (Fin 3 → ℕ)) n =
    invSeqAvoidCount ({![0, 1, 0], ![1, 1, 0], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]}
      : Set (Fin 3 → ℕ)) n := congrFun invSeq_wilf_010_120_201_210_101_110 n

#print axioms invSeq_wilf_010_120_201_210_101_110

end InversionSequenceWilf101110Test
end MetaMathlibExt
