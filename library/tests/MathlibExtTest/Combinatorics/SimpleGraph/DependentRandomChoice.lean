/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DependentRandomChoice
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open SimpleGraph Finset

-- A K₆ with a two-edge tail. Thirteen pairs have fewer than three common neighbors,
-- but their common-neighborhood sizes sum to just six. The exact bad-set budget leaves
-- room for three vertices; charging every bad pair the uniform penalty would not.
private abbrev tailGraph := fromRel (fun i j : Fin 8 =>
  (i < 6 ∧ j < 6) ∨ (i = 0 ∧ j = 6) ∨ (i = 6 ∧ j = 7))

private def badPairs := ((univ : Finset (Fin 8)).powersetCard 2).filter
  fun s => (tailGraph.commonNeighborFinsetOf s).card < 3

example : badPairs.card = 13 ∧ (∑ s ∈ badPairs, (tailGraph.commonNeighborFinsetOf s).card) = 6 ∧
    ∃ U : Finset (Fin 8), 3 ≤ U.card ∧ ∀ s ⊆ U, s.card = 2 →
      3 ≤ (tailGraph.commonNeighborFinsetOf s).card := by
  have moment : ∑ v, tailGraph.degree v = 34 := by decide +kernel
  have loss : ∑ s ∈ badPairs, (tailGraph.commonNeighborFinsetOf s).card = 6 := by decide +kernel
  refine ⟨by decide +kernel, loss, ?_⟩
  obtain ⟨U, size, safe⟩ := tailGraph.exists_avoiding_of_degree_moment badPairs
    (fun s hs => card_pos.mp (by rw [(mem_powersetCard.mp (mem_filter.mp hs).1).2]; decide)) 1 3
    (by simp [loss, moment])
  refine ⟨U, size, fun s sub eq => ?_⟩
  by_contra! few
  exact safe s (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, eq⟩, few⟩) sub

-- Ordered samples with repetition: on K₈, r=t=2 and m=2, the numerical bound is
-- (7²/8) - 28*(2/8)² = 35/8. In particular a four-vertex target is certified.
example : ∃ U : Finset (Fin 8), 4 ≤ U.card ∧ ∀ s ⊆ U, s.card = 2 →
    2 ≤ ((⊤ : SimpleGraph (Fin 8)).commonNeighborFinsetOf s).card := by
  apply dependent_random_choice_of_average_degree _ (t := 2) (by decide) (by decide)
  have edges : (⊤ : SimpleGraph (Fin 8)).edgeFinset.card = 28 := by decide +kernel
  dsimp only; rw [edges]; norm_num [Nat.choose]

-- This pattern has degrees 3 and 1 on the left, and 2,1,1,0 on the bounded side.
-- Prescribe the first two images in reverse order. The isolated right vertex still
-- needs an unused image: sending it to an existing vertex is not a copy.
private def pattern := fromRel (fun i j : Fin 2 ⊕ Fin 4 => match i, j with
  | .inl a, .inr b => (a = 0 ∧ b ≠ 3) ∨ b = 0
  | _, _ => False)
private instance : DecidableRel pattern.Adj := by
  intro i j; unfold pattern; rw [fromRel_adj]; cases i <;> cases j <;> infer_instance
private abbrev host := fromRel (fun i j : Fin 9 => i < 3 ∧ 3 ≤ j)
private lemma bipartite_pattern : pattern ≤ completeBipartiteGraph (Fin 2) (Fin 4) := by
  rintro (i | i) (j | j) adj <;> simp_all [pattern, fromRel_adj]

private def prescribed : Fin 2 ↪ Fin 9 := ⟨![2, 0], by
  change ∀ i j : Fin 2, _ → i = j; decide +kernel⟩

example : pattern.degree (.inl 0) = 3 ∧ ∃ C : Copy pattern host,
    C (.inl 0) = 2 ∧ C (.inl 1) = 0 ∧ C (.inr 3) ≠ C (.inr 0) := by
  let U : Finset (Fin 9) := {0, 1, 2}
  obtain ⟨C, extend⟩ := host.exists_copy_extending_of_common_neighbors pattern (r := 2) U
    (by decide) (by decide +kernel) bipartite_pattern (by decide +kernel) prescribed (by decide)
  refine ⟨by decide +kernel, C, extend 0, extend 1, ?_⟩
  exact fun eq => (by decide : (3 : Fin 4) ≠ 0) (Sum.inr.inj (C.injective eq))

-- Padding is essential: with U a singleton the unrestricted assertion about all pairs
-- is vacuous, but the edgeless host cannot even contain a single edge.
example : let U : Finset (Fin 2) := {0}
    (∀ s ⊆ U, s.card = 2 → 2 ≤ ((⊥ : SimpleGraph (Fin 2)).commonNeighborFinsetOf s).card) ∧
      ¬(⊤ : SimpleGraph (Fin 2)) ⊑ (⊥ : SimpleGraph (Fin 2)) := by
  refine ⟨by decide +kernel, fun ⟨C⟩ => ?_⟩
  exact C.toHom.map_adj (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by decide)

-- Only the right degree bound 2 enters the exponent, despite left degree 3. Substituting
-- a=2, b=4 gives the coefficient √38/2 and the exponent 3/2 for all host orders n>0.
example (n : ℕ) (hn : 0 < n) : (extremalNumber n pattern : ℝ) ≤
    Real.sqrt 38 / 2 * (n : ℝ) ^ (3/2 : ℝ) := by
  have h := extremalNumber_bipartite_bounded_degree pattern (r := 2) (by decide) bipartite_pattern
    (by decide +kernel) hn
  rw [Real.sqrt_eq_rpow]; norm_num at h ⊢; exact h
