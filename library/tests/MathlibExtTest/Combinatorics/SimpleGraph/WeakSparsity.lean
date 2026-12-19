/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.WeakSparsity
import MathlibExt.Combinatorics.SimpleGraph.BiCliques
import MathlibExt.Combinatorics.Graph.KovariSosTuran
import Mathlib.Logic.Equiv.Fin.Basic

open MetaMathlibExt SimpleGraph

-- Connect the forbidden-copy formulation to the roadmap's two sets of vertices.
private theorem contains_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (s t : ℕ) :
    G.ContainsBiclique s t ↔ completeBipartiteGraph (Fin s) (Fin t) ⊑ G := by
  rw [completeBipartiteGraph_isContained_iff]
  simp only [Fintype.card_fin]
  constructor
  · rintro ⟨A, B, hA, hB, -, h⟩
    exact ⟨A, B, hA, hB, h⟩
  · rintro ⟨A, B, hA, hB, h⟩
    exact ⟨A, B, hA, hB, Finset.disjoint_coe.mp h.disjoint, h⟩

-- Allowing t = 0 gives an equivalent criterion. Since the empty biclique occurs in every
-- graph, that witness works only for the empty class, for which the positive witness 1
-- also works.
example (C : Set FinGraph) : FinGraph.IsWeaklySparse C ↔
    ∃ t : ℕ, ∀ H ∈ C, (completeBipartiteGraph (Fin t) (Fin t)).Free H.G := by
  constructor
  · rintro ⟨t, -, ht⟩
    exact ⟨t, ht⟩
  · rintro ⟨_ | t, ht⟩
    · exact ⟨1, by decide, fun H hH => False.elim (ht H hH IsContained.of_isEmpty)⟩
    · exact ⟨t + 1, Nat.succ_pos _, ht⟩

-- The same t gives a Kővári–Sós–Turán edge bound across all orders in the class.
example (C : Set FinGraph) (h : FinGraph.IsWeaklySparse C) :
    ∃ t > 0, ∀ H ∈ C, ∀ [Fintype H.V] [DecidableRel H.G.Adj],
      let n := Fintype.card H.V
      t ≤ n → (2 : ℝ) * H.G.edgeFinset.card ≤
        ((t : ℝ) - 1) ^ (1 / (t : ℝ)) * ((n : ℝ) - t + 1) * (n : ℝ) ^ (1 - 1 / (t : ℝ)) +
          ((t : ℝ) - 1) * n := by
  obtain ⟨t, ht, hfree⟩ := h
  have : NeZero t := ⟨ht.ne'⟩
  refine ⟨t, ht, fun H hH _ _ htn => ?_⟩
  let n := Fintype.card H.V
  have he := Nat.mul_le_mul_left 2 (card_edgeFinset_le_extremalNumber (hfree H hH))
  have hz : 2 * H.G.edgeFinset.card ≤ zarankiewicz n n t t :=
    he.trans (two_mul_extremalNumber_le_zarankiewicz_symm (Fintype.card_fin t) (Fintype.card_fin t))
  exact (show (2 : ℝ) * H.G.edgeFinset.card ≤ zarankiewicz n n t t by exact_mod_cast hz).trans
    (kovari_sos_turan n n t t ht ht htn)

-- No finite graph can contain a biclique with more vertices in one part than in the host.
example (H : FinGraph) : FinGraph.IsWeaklySparse {H} := by
  have : Finite H.V := H.fin
  let _ := Fintype.ofFinite H.V
  let t := Fintype.card H.V + 1
  refine ⟨t, by omega, ?_⟩
  intro G hG
  obtain rfl : G = H := hG
  intro h
  obtain ⟨A, _, hA, _, _, _⟩ := (contains_iff G.G t t).mpr h
  have := A.card_le_univ
  omega

-- The class of all finite complete graphs has no uniform obstruction. This also detects a
-- mistaken induced-biclique interpretation: K_{t,t} for t ≥ 2 is not an induced clique.
example : ¬ FinGraph.IsWeaklySparse (Set.range cliqueFinGraph) := by
  rintro ⟨t, _, h⟩
  apply h (cliqueFinGraph (t + t)) (Set.mem_range_self _)
  exact isContained_top_iff.mpr ⟨finSumFinEquiv.toEmbedding⟩
