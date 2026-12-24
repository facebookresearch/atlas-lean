/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Assembly.CopyDepthMerge
meta import CSLibExt.Bioinformatics.Assembly.CopyDepthMerge

/-! # Synthetic fixtures for exact copy-depth merges -/

namespace CSLibExtTest.Bioinformatics.Assembly.CopyDepthMerge

open Cslib.Bioinformatics.Assembly.CopyDepthMerge
open Cslib.Algorithms.Lean (DirectedAdjacency)

private def adjacency {n : ℕ} (adj : Oriented n → List (Oriented n)) :
    DirectedAdjacency (Oriented n) where
  vertices := (List.finRange n).map (·, false) ++ (List.finRange n).map (·, true)
  vertices_nodup := by
    simp [List.nodup_append]
    constructor <;> exact List.Nodup.map (fun _ _ h => congrArg Prod.fst h) (List.nodup_finRange n)
  vertices_complete := by
    rintro ⟨i, b⟩
    cases b <;> simp
  adjacency := adj

private def input {n : ℕ} (ds : Fin n → ℚ) (arcs : List (Oriented n × Oriented n)) : Input n :=
  ⟨adjacency fun p => arcs.filterMap fun (a, b) => if a = p then some b else none,
    adjacency fun p => arcs.filterMap fun (a, b) => if b = p then some a else none, ds⟩

private def withLinks : Input 7 := input (fun i =>
    if i = 1 then 9 else if i = 3 then 9 else if i = 4 then 12 else 99)
  [((0, false), (1, false)), ((0, true), (1, false)), ((2, false), (1, false)),
    ((2, false), (4, false)), ((1, false), (3, false)), ((4, false), (5, true)),
    ((4, false), (6, true)), ((4, true), (6, true))]

private def initial : Labels 7 := #v[some [1, 2], none, none, none, none, some [9 / 2, 3 / 2], none]

-- Both orientations of source 0 survive and count twice. Source 2 is linked to a second
-- target and is filtered before the assigned-label test. At the other end of 4, only 5
-- belongs to a singleton oriented reverse list, even though 6 has just one unsigned source.
#guard sources withLinks 1 .incoming == [0, 0]
#guard sources withLinks 4 .outgoing == [5]
#guard (candidate withLinks (1 / 2) initial 1 .incoming).map (·.pieces) == some [1, 2, 1, 2]
#guard (candidate withLinks (1 / 2) initial 1 .incoming).map (·.error) == some (1 / 3)
#guard (candidate withLinks (1 / 2) initial 4 .outgoing).isNone
#guard (candidate withLinks (3 / 5) initial 4 .outgoing).map (·.error) == some (1 / 2)
#guard (candidate withLinks (1 / 2) (initial.set 0 none) 1 .incoming).isNone

-- The source labels need not add up to the reported depth of their segment (99 here).
-- The new copy depths add up to 9 in descending order, and the chain gets saturated.
#guard (run withLinks (1 / 2) initial).writes == 2
#guard (run withLinks (1 / 2) initial).labels.toArray ==
  #[some [1, 2], some [3, 3, 3 / 2, 3 / 2], none, some [3, 3, 3 / 2, 3 / 2], none,
    some [9 / 2, 3 / 2], none]
#guard (choose withLinks (1 / 2) (run withLinks (1 / 2) initial).labels).isNone

private def ties (d : ℚ) : Input 5 := input (fun i => if i = 2 then d else 4)
  [((0, false), (2, false)), ((2, false), (1, false)), ((4, false), (3, false))]

private def competing : Labels 5 := #v[some [4], some [3, 1], none, none, some [4]]

-- Rank and end order break score ties, but a later strictly better score wins.
#guard (choose (ties 4) (1 / 2) competing).map (fun c => (c.target, c.side, c.pieces)) ==
  some (2, .incoming, [4])
#guard (choose (ties 5) (1 / 2) competing).map (·.target) == some 3
#guard (candidate (ties 4) (1 / 2) competing 2 .outgoing).map (·.pieces) == some [3, 1]
#guard (choose (ties 4) 0 competing).isNone
#guard (candidate (ties 0) (1 / 2) competing 2 .incoming).isNone
#guard (candidate (ties 4) (1 / 2) (competing.set 0 (some [0, 0])) 2 .incoming).isNone

private def cycle : Input 2 := input (fun _ => 3)
  [((0, false), (1, false)), ((1, false), (0, false))]

#guard (run cycle (1 / 2) #v[none, none]).writes == 0
#guard (run cycle (1 / 2) #v[some [3], none]).labels.toArray == #[some [3], some [3]]
#guard (run cycle (1 / 2) #v[some [3], none]).writes == 1

end CSLibExtTest.Bioinformatics.Assembly.CopyDepthMerge
