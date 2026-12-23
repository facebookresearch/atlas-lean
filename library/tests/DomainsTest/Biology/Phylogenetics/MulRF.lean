/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.MulRF

open Phylogenetics.MajorityRulePlus Phylogenetics.MulRF Cslib.Bioinformatics.Phylogenetics.Splits

-- One internal edge separates the two copies of 0; the other separates species 2 and 3
-- from the rest. The anchor is one of the two copies.
private def gene : InputTree (Fin 4 × Bool) where
  leaves := {(0, false), (0, true), (1, false), (2, false), (3, false)}
  anchor := (0, false)
  splits := {{(0, true), (1, false)}, {(2, false), (3, false)}}
  valid := by
    simp [IsTreeOn, Compatible]
    decide

example : separating gene gene.splits = {{(2, false), (3, false)}} := by decide

-- Neither pendant edge for 0 induces a species split, but the retained copy does after
-- reduction. This changes the set of shared splits by a candidate-independent term.
example : inducedSplits gene = {{1}, {2}, {3}, {2, 3}} := by decide

example : reducedSplits gene = {{1}, {2}, {3}, {2, 3}, {1, 2, 3}} := by decide

-- The pendant edge of species 0 becomes an internal edge of the extension.
example : expand gene (reducedSplits gene) =
    {{(2, false), (3, false)}, {(1, false), (2, false), (3, false)}} := by decide

-- Two copies, but just one species: even the sole edge fails to induce a bipartition.
private def singleSpecies : InputTree (Fin 4 × Bool) where
  leaves := {(0, false), (0, true)}
  anchor := (0, false)
  splits := ∅
  valid := by simp [IsTreeOn]

example : inducedSplits singleSpecies = ∅ ∧ reducedSplits singleSpecies = ∅ := by decide

example : (editGraph gene.leaves gene.anchor).dist ⟨gene.splits, gene.valid⟩
    ⟨(collapse gene).splits, (collapse gene).valid⟩ = 1 := by
  rw [SimpleGraph.dist_eq_one_iff_adj, editGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨{(0, true), (1, false)}, by decide, by decide⟩⟩
  intro h
  exact absurd (congrArg Subtype.val h) (by decide)
