/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.NetworkSize
import DomainsTest.Biology.Phylogenetics.TreeOfBlobs

/-! # Network size tests for a tree and a network with parallel edges -/

open DomainsTest.Biology.Phylogenetics.TreeOfBlobs

-- The four-leaf tree has no reticulations.
example : Nat.card (Fin 7) + 1 = 2 * Nat.card (Fin 4) + 2 * 0 ∧
    Nat.card (Fin 6) + 1 = Nat.card (Fin 7) + 0 := by
  apply quartetTree.card_vertices_and_edges
  simp only [Nat.card_eq_fintype_card]
  decide

-- Both parallel edges enter the same reticulation above the only leaf.
example : Nat.card (Fin 3) + 1 = 2 * Nat.card (Fin 1) + 2 * 1 ∧
    Nat.card (Fin 3) + 1 = Nat.card (Fin 3) + 1 := by
  apply singleTaxonNetwork.card_vertices_and_edges
  simp only [Nat.card_eq_fintype_card]
  decide
