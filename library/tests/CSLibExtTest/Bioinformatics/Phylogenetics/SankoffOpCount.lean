/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Phylogenetics.SankoffOpCount

/-!
# Tests for the operation count of Sankoff's recursion
-/

open Cslib.Bioinformatics.Phylogenetics FelsensteinPruning Tree Parsimony

example : sankoffOpCount (leaf () : Tree Unit (Fin 3) Cost) = 3 := by decide

-- No state means no entries, even at an internal node.
example : sankoffOpCount (node (S := Fin 0) unitCost (leaf ()) unitCost (leaf ())) = 0 := by
  decide

-- One state: two leaf writes and three additions, with no comparisons.
example : sankoffOpCount (node (S := Unit) unitCost (leaf ()) unitCost (leaf ())) = 5 := by
  decide

-- Two states: three leaf tables and two internal tables. Changing the costs does not
-- change the count, even when every transition on the right edge is forbidden.
example (P : Bool → Bool → Cost) :
    sankoffOpCount (node P (node unitCost (leaf 0) unitCost (leaf 1))
      (fun _ _ => MinTropical.trop ⊤) (leaf 2)) = 34 := by
  rfl
