/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RegularEquipartition
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.RegularEquipartition

open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]

-- For a negative parameter no pair is regular.
example {γ : ℝ} (hγ : γ < 0) (A B : Finset V) : ¬ G.IsRegularPair γ A B := fun h =>
  absurd (h.abs_edgeDensity_sub_le subset_rfl subset_rfl
    ((mul_nonpos_of_nonpos_of_nonneg hγ.le (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _))
    ((mul_nonpos_of_nonpos_of_nonneg hγ.le (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)))
    (hγ.trans_le (abs_nonneg _)).not_ge

-- For the parameter `0` empty subsets are allowed, so a regular pair has density `0`.
example {A B : Finset V} (h : G.IsRegularPair 0 A B) : G.edgeDensity A B = 0 := by
  have := h.abs_edgeDensity_sub_le (empty_subset A) (empty_subset B) (by simp) (by simp)
  simpa using this

-- The pair of `{0}` and `{1, 2}` in the graph on three vertices with the single edge `{0, 1}` has
-- density `1 / 2`, and its subpairs have densities `0` and `1`. Deviations equal to the parameter
-- are allowed, so it is `1 / 2`-regular, although it is not `1 / 2`-uniform in Mathlib's sense.
private lemma density_one : (SimpleGraph.edge (0 : Fin 3) 1).edgeDensity {0} {1} = 1 := by
  have h : (SimpleGraph.edge (0 : Fin 3) 1).interedges {0} {1} = {(0, 1)} := by
    ext ⟨a, b⟩
    simp only [mk_mem_interedges_iff, edge_adj, mem_singleton, Prod.mk.injEq]
    decide +revert
  simp [edgeDensity_def, h]

private lemma density_two : (SimpleGraph.edge (0 : Fin 3) 1).edgeDensity {0} {2} = 0 := by
  have h : (SimpleGraph.edge (0 : Fin 3) 1).interedges {0} {2} = ∅ := by
    ext ⟨a, b⟩
    simp only [mk_mem_interedges_iff, edge_adj, mem_singleton, notMem_empty]
    decide +revert
  simp [edgeDensity_def, h]

private lemma density_one_two :
    (SimpleGraph.edge (0 : Fin 3) 1).edgeDensity {0} {1, 2} = 1 / 2 := by
  have h : (SimpleGraph.edge (0 : Fin 3) 1).interedges {0} {1, 2} = {(0, 1)} := by
    ext ⟨a, b⟩
    simp only [mk_mem_interedges_iff, edge_adj, mem_singleton, mem_insert, Prod.mk.injEq]
    decide +revert
  simp [edgeDensity_def, h]

example : (SimpleGraph.edge (0 : Fin 3) 1).IsRegularPair (1 / 2) {0} {1, 2} where
  left_nonempty := singleton_nonempty _
  right_nonempty := insert_nonempty _ _
  disjoint := by decide
  abs_edgeDensity_sub_le A' hA' B' hB' hA hB := by
    have hA1 := nonempty_of_mul_card_le (by norm_num) (singleton_nonempty _) hA
    have hB1 := nonempty_of_mul_card_le (by norm_num) (insert_nonempty _ _) hB
    obtain rfl := (subset_singleton_iff.mp hA').resolve_left hA1.ne_empty
    have hB2 : ∀ S : Finset (Fin 3), S ⊆ {1, 2} → S.Nonempty → S = {1} ∨ S = {2} ∨ S = {1, 2} := by
      decide
    rcases hB2 B' hB' hB1 with rfl | rfl | rfl <;>
      norm_num [density_one, density_two, density_one_two]

example : ¬ (SimpleGraph.edge (0 : Fin 3) 1).IsUniform (1 / 2 : ℝ) {0} {1, 2} := by
  intro h
  have hsub : ({2} : Finset (Fin 3)) ⊆ {1, 2} := by decide
  have := h (Finset.Subset.refl {0}) hsub (by norm_num) (by norm_num)
  norm_num [density_two, density_one_two] at this

variable [Fintype V] [DecidableEq V]

-- An equipartition is a partition whose class sizes pairwise differ by at most `1`.
example (P : Finpartition (univ : Finset V)) :
    P.IsEquipartition ↔ ∀ A ∈ P.parts, ∀ B ∈ P.parts, #A ≤ #B + 1 :=
  ⟨fun h _ hA _ hB => h hA hB, fun h _ _ hA hB => h _ hA _ hB⟩

-- `P` refines `Q` when each class of `P` lies inside a class of `Q`.
example (P Q : Finpartition (univ : Finset V)) :
    P ≤ Q ↔ ∀ A ∈ P.parts, ∃ B ∈ Q.parts, A ⊆ B :=
  Iff.rfl

-- There are `k.choose 2` unordered pairs of distinct classes in a partition with `k` classes.
example (P : Finpartition (univ : Finset V)) (γ : ℝ) :
    #(G.irregularPairs γ P) ≤ (#P.parts).choose 2 := by
  classical
  rw [← Sym2.card_image_offDiag, irregularPairs]
  exact card_le_card (image_subset_image (filter_subset _ _))

-- For a parameter at least `1`, every equipartition with a class is regular.
example {γ : ℝ} (hγ : 1 ≤ γ) {P : Finpartition (univ : Finset V)} (hne : P.parts.Nonempty)
    (hP : P.IsEquipartition) : G.IsRegularEquipartition γ P where
  parts_nonempty := hne
  isEquipartition := hP
  card_irregularPairs_le := by
    have : G.irregularPairs γ P = ∅ := by
      ext e
      induction e with
      | _ A B =>
        simp only [mk_mem_irregularPairs, notMem_empty, iff_false]
        rintro ⟨hA, hB, hne, h⟩
        exact h (isRegularPair_of_one_le hγ (P.nonempty_of_mem_parts hA)
          (P.nonempty_of_mem_parts hB) (P.disjoint hA hB hne))
    rw [this, card_empty, Nat.cast_zero]
    positivity

-- The partition into singletons of a nonempty vertex set is regular for every positive parameter.
example [Nonempty V] {γ : ℝ} (hγ : 0 < γ) :
    G.IsRegularEquipartition γ (⊥ : Finpartition (univ : Finset V)) :=
  .of_isUniform (Finpartition.parts_nonempty _ univ_nonempty.ne_empty)
    (Finpartition.bot_isEquipartition _) (Finpartition.bot_isUniform _ hγ)

-- Mathlib's regularity lemma gives regular equipartitions of bounded order.
example {γ : ℝ} (hγ : 0 < γ) {m : ℕ} (hm : 1 ≤ m) (hmV : m ≤ Fintype.card V) :
    ∃ P : Finpartition (univ : Finset V), G.IsRegularEquipartition γ P ∧ m ≤ #P.parts ∧
      #P.parts ≤ SzemerediRegularity.bound γ m := by
  obtain ⟨P, hP, hmP, hPb, hPu⟩ := szemeredi_regularity G hγ hmV
  exact ⟨P, .of_isUniform (card_pos.mp (hm.trans hmP)) hP hPu, hmP, hPb⟩

end MathlibExtTest.RegularEquipartition
