/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.SauerSpencer
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Sum

open Finset SimpleGraph
open scoped Classical

-- At every even order 2m, including 2, the strict product inequality is sharp: m independent
-- edges cannot avoid a clique on m+1 of the vertices. Both sides use existing graph operations.
private abbrev pairs (m : ℕ) := (⊥ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph Bool)
private abbrev obstacle (m : ℕ) :=
  (⊤ : SimpleGraph (Fin (m + 1))) ⊕g (⊥ : SimpleGraph (Fin (m - 1)))

private lemma pair_regular (m : ℕ) [∀ v, Fintype ((pairs m).neighborSet v)] :
    (pairs m).IsRegularOfDegree 1 := by
  intro v; rw [degree_boxProd]; simp [IsRegularOfDegree.top.degree_eq]

private lemma obstacle_degree (m : ℕ) : (obstacle m).maxDegree = m := by
  classical
  have left (a : Fin (m + 1)) : ((obstacle m).neighborSet (.inl a)).ncard = m := by
    rw [neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective, ncard_neighborSet]
    simp [IsRegularOfDegree.top.degree_eq]
  have lower := (obstacle m).degree_le_maxDegree (Sum.inl 0)
  rw [← ncard_neighborSet, left] at lower
  apply le_antisymm _ lower
  apply maxDegree_le_of_forall_degree_le; rintro (a | b)
  · rw [← ncard_neighborSet, left]
  · rw [← ncard_neighborSet, neighborSet_sum_inr]; simp

example (m : ℕ) (hm : 0 < m) :
    Fintype.card (Fin m × Bool) = Fintype.card (Fin (m + 1) ⊕ Fin (m - 1)) ∧
    2 * (pairs m).maxDegree * (obstacle m).maxDegree = Fintype.card (Fin m × Bool) ∧
    ¬ ∃ e : (Fin m × Bool) ≃ (Fin (m + 1) ⊕ Fin (m - 1)),
      ∀ ⦃a b⦄, (pairs m).Adj a b → ¬ (obstacle m).Adj (e a) (e b) := by
  classical
  have : Nonempty (Fin m × Bool) := ⟨⟨⟨0, hm⟩, false⟩⟩
  refine ⟨by simp; omega, ?_, ?_⟩
  · have md : (pairs m).maxDegree = 1 := by
      apply IsRegularOfDegree.maxDegree_eq
      exact @pair_regular m (fun v => Subtype.fintype (· ∈ (pairs m).neighborSet v))
    rw [md, obstacle_degree]; simp [mul_comm]
  · let S := (univ : Finset (Fin (m + 1))).map (Function.Embedding.inl : _ ↪ _ ⊕ Fin (m - 1))
    refine IsRegularOfDegree.not_packing_of_large_clique (F := pairs m) (H := obstacle m)
      (S := S) (pair_regular m) ?_ ?_
    · rintro x hx y hy hne
      obtain ⟨a, _, rfl⟩ := mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := mem_map.mp hy
      exact (sum_adj_inl ..).mpr (fun eq => hne (congrArg Sum.inl eq))
    · simp [S]; omega

-- A positive example with different vertex types: in a K₁₀ host missing a spanning cycle,
-- we can still prescribe which 2-regular spanning graph to find (here, two disjoint pentagons).
open Classical in
example : let F := cycleGraph 5 ⊕g cycleGraph 5
    let D := (cycleGraph 10)ᶜ
    ∃ S : D.Subgraph, S.IsSpanning ∧ (∀ w, S.degree w = 2) ∧ Nonempty (F ≃g S.coe) := by
  classical
  dsimp only
  refine IsRegularOfDegree.exists_spanning_iso_of_dense_host (F := cycleGraph 5 ⊕g cycleGraph 5)
    (r := 2) ?_ (cycleGraph 10)ᶜ (by decide) ?_
  · rintro (v | v)
    · rw [← ncard_neighborSet, neighborSet_sum_inl,
        Set.ncard_image_of_injective _ Sum.inl_injective, ncard_neighborSet]
      exact cycleGraph_degree_three_le
    · rw [← ncard_neighborSet, neighborSet_sum_inr,
        Set.ncard_image_of_injective _ Sum.inr_injective, ncard_neighborSet]
      exact cycleGraph_degree_three_le
  have lb : 7 ≤ (cycleGraph 10)ᶜ.minDegree := by
    apply le_minDegree_of_forall_le_degree; intro v
    rw [degree_compl, Fintype.card_fin, cycleGraph_degree_three_le]
  rw [Fintype.card_fin]; omega

-- Equality can also allow a packing: the two forbidden edges are exactly the within-part
-- pairs, and the other graph has every edge between the parts (a four-cycle).
private abbrev cross := (⊤ : SimpleGraph (Fin 2)).comap (Prod.fst : Fin 2 × Bool → Fin 2)

example : 2 * (pairs 2).maxDegree * cross.maxDegree = 4 ∧
    ∃ e : Equiv.Perm (Fin 2 × Bool), ∀ ⦃a b⦄, (pairs 2).Adj a b → ¬ cross.Adj (e a) (e b) := by
  classical
  have d : (pairs 2).maxDegree = 1 := by
    apply IsRegularOfDegree.maxDegree_eq
    exact @pair_regular 2 (fun v => Subtype.fintype (· ∈ (pairs 2).neighborSet v))
  refine ⟨?_, ⟨Equiv.refl _, ?_⟩⟩
  · rw [d]; decide +kernel
  · intro a b h crossEdge
    have within : a.2 ≠ b.2 ∧ a.1 = b.1 := by simpa [pairs, boxProd_adj] using h
    exact crossEdge within.2
