/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.TypedAncestralSelectionGraph

/-!
# Tests for typing an ancestral selection graph
-/

namespace DomainsTest.Biology.TypedAncestralSelectionGraph

open Domains.Biology.PopulationGenetics.AncestralSelectionGraph
open WantedExt.Biology.TypedAncestralSelectionGraphWanted
open TypedASG

-- The two potential parents of line 0 have labels 1 (incoming) and 2 (continuing).
private def splitLine : ASGStream := fun _ => (0, .branch 0)

-- Ties in type are resolved in opposite orders under the two modes of selection.
example : (resolve 1 false 1 (fun _ => 0, splitLine)).parent 0 = 1 ∧
    (resolve 1 true 1 (fun _ => 0, splitLine)).parent 0 = 2 ∧
    (resolve 1 false 1 (fun _ => 1, splitLine)).parent 0 = 2 ∧
    (resolve 1 true 1 (fun _ => 1, splitLine)).parent 0 = 1 := by decide

-- A mutation on the continuing line changes the selected parent. Only that line is traced.
private def marked : ASGStream
  | 0 => (0, .branch 0)
  | _ + 1 => (1, .mutation 2 0)

example : let z := resolve 1 true 2 (fun _ => 1, marked)
    z.types 0 0 = 0 ∧ z.parent 0 = 2 ∧ z.parent 1 = 0 ∧
    1 ∉ z.genealogy 1 ∧ 2 ∈ z.genealogy 1 ∧ 2 ∈ z.genealogy 2 ∧ 2 ∉ z.genealogy 3 := by
  decide

-- Both descendants inherit the single common parent's type, and inactive entries are zero.
example : let z := resolve 2 false 1 (fun _ => 1, fun _ => (0, .coalesce 0 1))
    z.types 0 0 = 1 ∧ z.types 0 1 = 1 ∧ z.types 0 2 = 0 ∧ z.types 2 0 = 0 ∧
    2 ∈ z.genealogy 1 ∧ 0 ∉ z.genealogy 1 ∧ 1 ∉ z.genealogy 1 := by decide

-- With no events in the prefix, even a branching at index zero is ignored.
example : let z := resolve 1 false 0 (fun _ => 1, splitLine)
    z.types 0 0 = 1 ∧ z.types 0 1 = 0 ∧ z.parent 0 = 0 ∧ 0 ∈ z.genealogy 0 := by decide

-- The event exactly at the horizon is included; later ones are not.
example : (typeGraph 1 false 1 (fun _ => 0, fun k => (k + 1, .branch 0))).parent 0 = 1 := by
  let g : ASGStream := fun k => (k + 1, .branch 0)
  have hs : {k : ℕ | (g k).1 ≤ 1} = {0} := by
    ext k
    simp [g]
  have hm : horizonEventCount g 1 = 1 := by rw [horizonEventCount, hs, Set.ncard_singleton]
  change (resolve 1 false (horizonEventCount g 1) (fun _ => 0, g)).parent 0 = 1
  rw [hm]
  rfl

end DomainsTest.Biology.TypedAncestralSelectionGraph
