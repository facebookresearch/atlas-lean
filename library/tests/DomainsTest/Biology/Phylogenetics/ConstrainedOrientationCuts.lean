/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.ConstrainedOrientationCuts

/-! Subdividing the sole edge of a two-taxon tree gives the usual rooted cherry. -/

open SimpleGraph Domains.Biology.Phylogenetics

private abbrev tree := (⊤ : SimpleGraph Bool)

private def cherry : RootEdgeNetwork {v // tree.degree v = 1} tree where
  a := false
  b := true
  rootEdge := by decide
  connected := preconnected_top
  noTwo := by decide
  labels := Equiv.refl _
  taxaNonempty := ⟨⟨false, by decide⟩⟩

example : ∃! D, cherry.IsConstrainedOrientation (fun _ => 1) D := by
  have h := cherry.existsUnique_binaryOrientation_iff (by decide) ∅
  have no : ¬∃ M C, cherry.IsReticulationCut ∅ M C := by
    rintro ⟨M, C, cut, sub, _⟩
    obtain ⟨v, hv⟩ := cut.1
    simpa using sub hv
  simpa using h.mpr ⟨no, by decide⟩

example : ¬∃! D, cherry.IsConstrainedOrientation (fun v => if v = false then 2 else 1) D := by
  intro h
  have hc := cherry.existsUnique_binaryOrientation_iff (by decide) {false}
  have wrong : (1 : ℕ) = tree.edgeFinset.card + 1 - Fintype.card Bool :=
    (hc.mp (by simpa using h)).2
  exact (by decide : (1 : ℕ) ≠ tree.edgeFinset.card + 1 - Fintype.card Bool) wrong
