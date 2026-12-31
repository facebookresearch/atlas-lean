/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.MulRFOptimal

open Phylogenetics.MajorityRulePlus Phylogenetics.MulRF
open Cslib.Bioinformatics.Phylogenetics.Splits

/-!
Tests for `Domains.Biology.Phylogenetics.MulRFOptimal`:
- verifies `editGraph_dist_eq_card_symmDiff` on a two-split gene tree and its collapsed tree
  (distance `1`), and between the gene tree and the star tree (distance `2`);
- checks the axiom footprint of `optimalMulRF_iff_reducedRF_iff_maximumSupport` and
  `editGraph_dist_eq_card_symmDiff`.
-/

private def gene : InputTree (Fin 4 × Bool) where
  leaves := {(0, false), (0, true), (1, false), (2, false), (3, false)}
  anchor := (0, false)
  splits := {{(0, true), (1, false)}, {(2, false), (3, false)}}
  valid := by
    simp [IsTreeOn, Compatible]
    decide

example : (editGraph gene.leaves gene.anchor).dist ⟨gene.splits, gene.valid⟩
    ⟨(collapse gene).splits, (collapse gene).valid⟩ = 1 :=
  (editGraph_dist_eq_card_symmDiff gene.valid (collapse gene).valid).trans (by decide)

example : (editGraph gene.leaves gene.anchor).dist ⟨gene.splits, gene.valid⟩
    ⟨∅, gene.valid.1, by simp, by simp⟩ = 2 :=
  (editGraph_dist_eq_card_symmDiff gene.valid ⟨gene.valid.1, by simp, by simp⟩).trans (by decide)

#print axioms editGraph_dist_eq_card_symmDiff
#print axioms optimalMulRF_iff_reducedRF_iff_maximumSupport
