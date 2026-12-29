/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.DolloScoreOneTree

/-! # Tests for the Dollo score of a binary character -/

@[expose] public section

open Domains.Biology.Phylogenetics.Dollo
open MathlibExt.Biology.Phylogenetics.TreeCount (PlaneTree)

private def fork : PlaneTree (Fin 4) :=
  .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))

example : oneTree (fun _ => false) fork = (false, (false, (), ()), (false, (), ())) := rfl
example : score (fun x => x == 2) fork = 0 := (score_via_oneTree _ _).1 (by decide)
example : score (fun _ => true) fork = 0 := by rw [score_eq_oneTree_losses]; rfl

-- A cherry of positive leaves need not contain the ambient root.
example : oneTree (fun x => decide (x < 2)) fork = (false, (true, (), ()), (false, (), ())) := rfl

-- With a positive leaf in each cherry, both cherry roots have degree two in the 1-tree,
-- as does the ambient root. Its parent is not a fourth marked neighbor.
example : degreeTwo (fun x => x == 0 || x == 2) fork false
    (oneTree (fun x => x == 0 || x == 2) fork) = 3 := rfl
example : score (fun x => x == 0 || x == 2) fork = 2 := by rw [score_eq_oneTree_losses]; rfl
example : score (fun x => x != 0) fork = 1 := by rw [score_eq_oneTree_losses]; rfl

-- Starting the two cherries independently would save no loss and would spend two gains.
example : transitions (fun x => x == 0 || x == 2) true fork false
    (false, (true, (), ()), (true, (), ())) = 2 := rfl
example : maximalZeroRoots (fun x => x == 0 || x == 2) fork false = 2 := rfl
open Cslib.Bioinformatics.Phylogenetics.Parsimony (fitch) in
example : (fitch (fun x => x == 2) (fitchTree fork)).2 = 1 := by decide
