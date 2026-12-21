/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.BalancedDenseSubgraphs
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Tactic.NormNum

/-!
# Tests for prescribed-order local sparsity

Eight is the first order where a bipartite graph can have twice as many edges as vertices:
$K_{4,4}$ has exactly sixteen edges. Excluding this threshold excludes even non-induced copies.
-/

namespace MathlibExtTest.GraphTheory.BalancedDenseSubgraphs

open SimpleGraph MathlibExt.GraphTheory.BalancedSubgraphLogDensityErdosProblem803Wanted

private theorem no_four_by_four {n : ℕ} {G : SimpleGraph (Fin n)}
    (sparse : ∀ H : G.Subgraph, H.verts.ncard = 8 → H.edgeSet.ncard < 16) :
    ¬ completeBipartiteGraph (Fin 4) (Fin 4) ⊑ G := by
  classical
  intro sub
  obtain ⟨H, ⟨iso⟩⟩ := sub.exists_iso_subgraph
  have size : H.verts.ncard = 8 := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr iso.toEquiv]; simp
  have two : H.coe.edgeSet.ncard = 16 := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr iso.mapEdgeSet, Nat.card_coe_set_eq]
    change (completeBipartiteGraph (Fin 4) (Fin 4)).edgeSet.encard.toNat = 16
    simp [encard_edgeSet_completeBipartiteGraph]
  have count : H.edgeSet.ncard = H.coe.edgeSet.ncard := by
    rw [← H.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
      (Sym2.map.injective Subtype.val_injective)]
  have := sparse H size; omega

-- The construction counts undirected edges once. With m=8, d=64 and q=64·8⁴+1 the
-- guaranteed graph has average degree 64, yet it has no copy of the 4-by-4 biclique.
example : ∃ G : SimpleGraph (Fin 33554560), G.Colorable 2 ∧
    G.edgeSet.ncard = 1073745920 ∧ ¬ completeBipartiteGraph (Fin 4) (Fin 4) ⊑ G := by
  obtain ⟨G, bip, edges, sparse⟩ := exists_sparse_prescribed_order 8 64 262145
    (by decide) (by decide)
  exact ⟨G, bip, edges, no_four_by_four sparse⟩

-- The lower bound N on the ambient order is arbitrary, and the local cutoff is strict.
example (N : ℕ) : ∃ n ≥ N, ∃ G : SimpleGraph (Fin n),
    (n : ℝ) * Real.log n ≤ G.edgeSet.ncard ∧ ¬ completeBipartiteGraph (Fin 4) (Fin 4) ⊑ G := by
  obtain ⟨n, hn, G, _, dense, sparse⟩ := exists_logDense_sparse_order 8 (by decide) N
  exact ⟨n, hn, G, dense, no_four_by_four sparse⟩

-- Order zero cannot be added to the local strict bound, even for the empty ambient graph.
example (G : SimpleGraph (Fin 0)) :
    ¬ ∀ H : G.Subgraph, H.verts.ncard = 0 → H.edgeSet.ncard < 0 := by
  intro h; exact Nat.not_lt_zero _ (h ⊥ (by simp))

-- The layer count need not be at least twice the prescribed order.
example : ∃ G : SimpleGraph (Fin 10), G.Colorable 2 ∧ G.edgeSet.ncard = 5 ∧
    ∀ H : G.Subgraph, H.verts.ncard = 1 → H.edgeSet.ncard < 2 :=
  exists_sparse_prescribed_order 1 1 5 (by decide) (by decide)

-- The base-two density also rules out a non-induced four-by-four biclique at arbitrary order.
example (N : ℕ) : ∃ n ≥ N, ∃ G : SimpleGraph (Fin n),
    (n : ℝ) * (Real.log n / Real.log 2) ≤ G.edgeSet.ncard ∧
      ¬ completeBipartiteGraph (Fin 4) (Fin 4) ⊑ G := by
  obtain ⟨n, hn, G, _, dense, sparse⟩ := exists_logTwoDense_sparse_order 8 N (by decide)
  exact ⟨n, hn, G, dense, no_four_by_four sparse⟩

-- A single sufficiently dense graph cannot satisfy the local bound simultaneously at every order.
example {n : ℕ} (G : SimpleGraph (Fin n)) (hlog : 2 ≤ Real.log n)
    (dense : (n : ℝ) * Real.log n ≤ G.edgeSet.ncard) :
    ¬ (∀ H : G.Subgraph, H.verts.ncard = n → H.edgeSet.ncard < 2 * n) := by
  intro sparse
  have hv : (⊤ : G.Subgraph).verts.ncard = n := by simp
  have h := sparse ⊤ hv
  have he : (⊤ : G.Subgraph).edgeSet = G.edgeSet := rfl
  rw [he] at h
  have hs : (G.edgeSet.ncard : ℝ) < 2 * n := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n)]

end MathlibExtTest.GraphTheory.BalancedDenseSubgraphs
