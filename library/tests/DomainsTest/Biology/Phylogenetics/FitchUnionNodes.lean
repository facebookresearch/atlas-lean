/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.FitchUnionNodes
import all Domains.Biology.Phylogenetics.FitchUnionNodes

open Cslib.Bioinformatics.Phylogenetics Parsimony
open MathlibExt.Biology.Phylogenetics.TreeCount
open WantedExt.Biology.PairwiseHomoplasyWanted (unitTree)
open Domains.Biology.Phylogenetics.FitchUnionNodes

namespace DomainsTest.Biology.Phylogenetics.FitchUnionNodes

-- A tree on the taxa `0, 1, 2` with leaf `1` next to the root and the cherry `(2, 0)` below it,
-- and the character with three states that gives each taxon its own state.
def threeTaxa : PlaneTree (Fin 3) := .node (.leaf 1) (.node (.leaf 2) (.leaf 0))

def ownState : Fin 3 → Fin 3 := id

-- The first phase gives the cherry the set `{0, 2}` and the root the set `{0, 1, 2}`; at the
-- address `[false, true]`, which names no node, the Fitch set is empty.
example : fitchSetAt ownState threeTaxa [true] = {0, 2} := by decide

example : fitchSetAt ownState threeTaxa [] = {0, 1, 2} := by decide

example : fitchSetAt ownState threeTaxa [false, true] = ∅ := by decide

-- So the union nodes are the root and the cherry, and the count of Fitch's algorithm is `2`.
example : fitchUnionNodes ownState threeTaxa = {[], [true]} := by decide

example : (fitch ownState (unitTree (S := Fin 3) threeTaxa)).2 = 2 := by
  rw [fitch_score_eq_card_fitchUnionNodes]
  decide

-- On `threeTaxa`, no constant character has a union node.
example : ∀ c : Fin 3, fitchUnionNodes (fun _ : Fin 3 => c) threeTaxa = ∅ := by decide

-- A single leaf has no union node, whatever the character.
example {N : ℕ} {S : Type*} [DecidableEq S] (f : Fin N → S) (a : Fin N) :
    fitchUnionNodes f (.leaf a) = ∅ :=
  fitchUnionNodes_leaf f a

end DomainsTest.Biology.Phylogenetics.FitchUnionNodes
