/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.StableXSets.SharedCherry

/-! Tests for folded path projections, display, and the obstruction from a shared cherry. -/

open StablePhylogenetics StablePhylogenetics.Network
open Domains.Biology.Phylogenetics.ConsensusMonotonicity (Hierarchy)

-- A stable example with three reticulations: a bijective selection also certifies display.
example (T : Hierarchy (Fin 3)) (hb : threePairNetwork.IsBaseTree T) :
    threePairNetwork.Displays T := by
  obtain ⟨h, _, hs, _⟩ := threePairNetwork_stable_not_treeSibling
  have pre := displayed_and_base_trees_via_x_sets threePairNetwork h.toSemiResolved
    (by decide) h.rootBinary T
  obtain ⟨_, display, base⟩ := pre.2.2 hs
  obtain ⟨C, he, bij⟩ := base.mp hb
  exact display.mpr ⟨C, he, bij.1⟩

-- No other selection endorsing this same four-taxon tree can repair its reconvergence.
example : ∃ T : Hierarchy (Fin 4), (∃ C : SharedCherry.net.XSet, C.Endorses T) ∧
    ∀ D : SharedCherry.net.XSet, D.Endorses T → ¬D.fan.Embedded := by
  obtain ⟨_, _, T, C, he, hd⟩ := SharedCherry.endorsed_not_displayed
  exact ⟨T, ⟨C, he⟩, fun D e emb ↦ hd ⟨D.fan, (D.subdivision_iff T).mpr ⟨emb, e⟩⟩⟩
