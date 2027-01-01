/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.BQuartetInference
import DomainsTest.Biology.Phylogenetics.TreeOfBlobs

/-! # Tests for B-quartet inference and taxon restriction -/

open Graph Domains.Biology.Phylogenetics.TreeOfBlobs
open DomainsTest.Biology.Phylogenetics.TreeOfBlobs WantedExt.Biology.BQuartetInferenceWanted

namespace DomainsTest.Biology.Phylogenetics.BQuartetInference

-- Restrict the two-cycle network to leaf 3. Both parallel edges above the LSA survive,
-- but the edge to the unselected leaf 4 does not.
example : let G := taxonRestrictionGraph twoCycleNetwork {0}
    G.IsLink 0 0 1 ∧ G.IsLink 1 0 1 ∧ (4 : Fin 5) ∉ E(G) := by
  let N := twoCycleNetwork
  let G := taxonRestrictionGraph N {0}
  have path : Relation.ReflTransGen N.toDigraph.Adj 1 (N.leaf 0) :=
    .head ⟨2, rfl, rfl⟩ (.single ⟨3, rfl, rfl⟩)
  have h₁ : (1 : Fin 5) ∈ V(G) := ⟨0, rfl, path⟩
  have h₀ : (0 : Fin 5) ∈ V(G) := ⟨0, rfl, .head ⟨0, rfl, rfl⟩ path⟩
  refine ⟨⟨Or.inl ⟨rfl, rfl⟩, h₀, h₁⟩, ⟨Or.inl ⟨rfl, rfl⟩, h₀, h₁⟩, ?_⟩
  have h₄ : N.leaf 1 ∉ V(G) := by
    rintro ⟨x, hx, h⟩
    obtain rfl : x = 0 := hx
    rcases h.cases_head with eq | ⟨_, ⟨i, hi, _⟩, _⟩
    · exact (by decide : (1 : Fin 2) ≠ 0) (N.leaf_injective eq)
    · exact N.src_ne_leaf 1 i hi
  intro h
  obtain ⟨u, v, he⟩ := Graph.exists_isLink_of_mem_edgeSet h
  rcases he.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact h₄ he.right_mem
  · exact h₄ he.left_mem

variable {X V E : Type*} [Finite V] [Finite E] (N : RootedBinaryNetwork X V E) (a b c d e : X)

-- A resolved ae|bc alone does not qualify as separation on the induced network.
example : let S : Set X := {a, b, c, e}
    let T := (taxonRestrictionGraph N S).treeOfBlobs.suppressDegreeTwo
    let v (x : X) (hx : x ∈ S) := restrictionTaxonVertex N S x hx
    let A := v a (by simp [S]); let B := v b (by simp [S])
    let C := v c (by simp [S]); let D := v e (by simp [S])
    DisplaysQuartet T A D B C → ¬ DisplaysQuartet T A B C D → ¬ DisplaysQuartet T A C B D →
      ¬ InducedBOrSeparated N a b c e := by
  dsimp only [InducedBOrSeparated]
  tauto

-- The third induced alternative alone suffices for both quartets involving b.
example [Finite X] (h₅ : 5 ≤ Nat.card X) (hd : [a, b, c, d, e].Nodup)
    (habcd : N.IsBQuartet a b c d) (hbcde : N.IsBQuartet b c d e)
    (hacde : InducedBOrSeparated N a c d e) : N.IsBQuartet a b c e ∧ N.IsBQuartet a b d e := by
  have h := bQuartet_inference N a b c d e h₅ hd habcd hbcde (.inr (.inr hacde))
  exact ⟨h.1, h.2.1⟩

end DomainsTest.Biology.Phylogenetics.BQuartetInference
