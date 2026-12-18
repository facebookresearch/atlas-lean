/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TopTwoLocalPopulation
import Mathlib.Tactic

-- Each bin counts the possible score tickets of a bidder, or a no-show.
-- Book one: each of three potential bidders appears on one coin face.
-- Book two: all three appear. Half their tickets replace no-shows with a bottom bid;
-- four of the six tickets now carry that bid.
-- Tally actual triples by their number of exceedances rather than using a PGF.
private def counts (codes : List ℕ) (t k : ℕ) :=
  (codes.map fun i => (codes.map fun j => (codes.map fun l =>
    if ([i,j,l].filter fun x => t<x).length=k then 1 else 0).sum).sum).sum
private def bidTicketsAbsent := [0,0,0,1,2,3]
private def shown := [1,1,1,1,2,3]

example : (List.range 2).all (fun j => (List.range 2).all fun k =>
    counts bidTicketsAbsent (j+1) k==counts shown (j+1) k)=true ∧ counts bidTicketsAbsent 0 0=27 ∧
    counts shown 0 0=0 := by decide
