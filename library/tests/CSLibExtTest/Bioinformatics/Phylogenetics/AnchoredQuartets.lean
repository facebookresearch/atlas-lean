/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.AnchoredQuartets
public import CSLibExtTest.Bioinformatics.Phylogenetics.Splits

/-!
# Tests for anchored quartet queries

A three-against-three split gives four distinct queries. Two trees on the same four taxa
give opposite answers to the same anchored test. A singleton side requires no queries.
-/

open Cslib.Bioinformatics.Phylogenetics.Splits
open CSLibExtTest.Bioinformatics.Phylogenetics.Splits

example : anchoredQuartetQueries ({0, 1, 2} : Finset ℕ) {3, 4, 5} 1 5 =
    {(0, 3), (0, 4), (2, 3), (2, 4)} := by decide

example : ((anchoredQuartetQueries ({0, 1, 2} : Finset ℕ) {3, 4, 5} 1 5).image
    fun p => ({1, p.1, 5, p.2} : Finset ℕ)).card = 4 := by
  rw [card_image_anchoredQuartetQueries (by decide) (by decide) (by decide)]
  decide

example : [1, 2, 5, 3].Nodup := by
  exact nodup_of_mem_anchoredQuartetQueries (A := {0, 1, 2}) (B := {3, 4, 5})
    (a := 1) (b := 5) (p := (2, 3)) (by decide) (by decide) (by decide) (by decide)

example : anchoredQuartetQueries ({0} : Finset ℕ) {1, 2, 3} 0 2 = ∅ := by decide

example : ({1} : Finset (Fin 4)) ∈ edgeSplits T₁ := by
  rw [mem_edgeSplits_iff_anchoredQuartetQueries T₁ (a := 1) (b := 0) (by decide) (by decide)]
  simp [anchoredQuartetQueries]

example : ∀ p ∈ anchoredQuartetQueries ({1, 2} : Finset (Fin 4)) {0, 3} 2 3,
    DisplaysQuartet T₁ 2 p.1 3 p.2 := by
  rw [show ({0, 3} : Finset (Fin 4)) = {1, 2}ᶜ by decide,
    ← mem_edgeSplits_iff_anchoredQuartetQueries T₁ (by decide) (by decide),
    ← splitSet_eq_edgeSplits T₁ 0, splitSet, clusterSet_T₁]
  decide

example : ¬ ∀ p ∈ anchoredQuartetQueries ({1, 2} : Finset (Fin 4)) {0, 3} 2 3,
    DisplaysQuartet T₂ 2 p.1 3 p.2 := by
  rw [show ({0, 3} : Finset (Fin 4)) = {1, 2}ᶜ by decide,
    ← mem_edgeSplits_iff_anchoredQuartetQueries T₂ (by decide) (by decide),
    ← splitSet_eq_edgeSplits T₂ 0, splitSet, clusterSet_T₂]
  decide
