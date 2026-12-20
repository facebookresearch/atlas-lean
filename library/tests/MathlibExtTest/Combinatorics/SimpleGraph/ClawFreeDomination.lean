/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.ClawFreeDomination

open SimpleGraph Finset

private abbrev dominates {V} (G : SimpleGraph V) (S : Finset V) :=
  ∀ v, v ∈ S ∨ ∃ u, u ∈ S ∧ G.Adj u v

private abbrev independent {V} (G : SimpleGraph V) (S : Finset V) :=
  ∀ a, a ∈ S → ∀ b, b ∈ S → a ≠ b → ¬G.Adj a b

-- On P₅ an optimum has size two, but retaining the specified middle vertex forces both
-- ends. The input 123 is not independent; its only independent completion retaining 2
-- and costing at most three is 024. Thus retaining vertices need not preserve optimality.
private abbrev path5 := fromRel (fun a b : Fin 5 => a.val + 1 = b.val)

private lemma path_claw : path5.IsClawFree := by unfold IsClawFree; decide +kernel

example : path5.dominationNumber = 2 ∧ path5.indepDominationNumber = 2 := by
  have hi := path5.dominationNumber_le_card (S := {1, 3}) (by decide : dominates path5 {1, 3})
  obtain ⟨S, size, dom⟩ := path5.exists_dominationNumber_eq_card
  have lo := (by decide +kernel : ∀ S : Finset (Fin 5), dominates path5 S → 2 ≤ S.card) S dom
  rw [path_claw.indepDominationNumber_eq]; have : ({1, 3} : Finset (Fin 5)).card = 2 := by decide
  omega

example : ∃! S : Finset (Fin 5), 2 ∈ S ∧ S.card ≤ 3 ∧ path5.IsIndepDominating S := by
  let D : Finset (Fin 5) := {1, 2, 3}
  let I : Finset (Fin 5) := {2}
  obtain ⟨S, keep, n, hs⟩ := path_claw.exists_indepDominating_superset (D := D) (I := I)
    (by decide : dominates path5 D) (by decide) (by decide : independent path5 I)
  have only : ∀ T : Finset (Fin 5), 2 ∈ T → T.card ≤ 3 → independent path5 T →
      dominates path5 T → T = {0, 2, 4} := by decide +kernel
  have two := keep (show (2 : Fin 5) ∈ I by decide)
  have three : S.card ≤ 3 := n.trans (by decide)
  refine ⟨S, ⟨two, three, hs⟩, fun T ⟨ht, nt, it, dt⟩ => ?_⟩
  exact (only T ht nt it dt).trans (only S two three hs.1 hs.2).symm

-- Joining the two centers of two 2-leaf stars gives γ = 2 and i = 3. Check the
-- optimization against *all* vertex subsets, not just the two displayed witnesses.
private abbrev doubleStar := fromRel (fun a b : Fin 6 =>
  (a = 0 ∧ b ∈ ({1, 2, 3} : Finset _)) ∨ (a = 1 ∧ b ∈ ({4, 5} : Finset _)))

private instance : DecidableRel doubleStar.Adj := fun a b => by
  unfold doubleStar; rw [fromRel_adj]; infer_instance

example : doubleStar.dominationNumber = 2 ∧ doubleStar.indepDominationNumber = 3 := by
  have hi := doubleStar.dominationNumber_le_card (S := {0, 1})
    (by decide : dominates doubleStar {0, 1})
  have hj := doubleStar.indepDominationNumber_le_card (S := {0, 4, 5})
    ⟨(by decide : independent doubleStar {0, 4, 5}), (by decide : dominates doubleStar {0, 4, 5})⟩
  obtain ⟨S, size, dom⟩ := doubleStar.exists_dominationNumber_eq_card
  obtain ⟨T, count, ind, dt⟩ := doubleStar.exists_indepDominationNumber_eq_card
  have := (by decide +kernel : ∀ A : Finset (Fin 6), dominates doubleStar A → 2 ≤ A.card) S dom
  have := (by decide +kernel : ∀ A : Finset (Fin 6), independent doubleStar A →
    dominates doubleStar A → 3 ≤ A.card) T ind dt
  have : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
  have : ({0, 4, 5} : Finset (Fin 6)).card = 3 := by decide
  omega

-- On the four-vertex path, the middle edge alone is a maximal matching. If an end edge
-- is specified instead, the maximal matching must also contain the opposite end edge.
private abbrev P := fromRel (fun a b : Fin 4 => a.val + 1 = b.val)
private def firstEdge : P.edgeSet := ⟨s(0, 1), by decide⟩
private def middleEdge : P.edgeSet := ⟨s(1, 2), by decide⟩
private def lastEdge : P.edgeSet := ⟨s(2, 3), by decide⟩

private lemma edges (e : P.edgeSet) : e = firstEdge ∨ e = middleEdge ∨ e = lastEdge := by
  obtain ⟨⟨a, b⟩, h⟩ := e
  have eq := (by decide +kernel : ∀ a b, P.Adj a b → s(a, b) = firstEdge.val ∨
    s(a, b) = middleEdge.val ∨ s(a, b) = lastEdge.val) a b h
  simpa only [Subtype.ext_iff] using eq

private lemma coversMiddle : P.lineGraph.IsDominating ({middleEdge} : Finset P.edgeSet) := by
  intro v; rcases edges v with rfl | rfl | rfl
  · exact .inr ⟨middleEdge, by simp,
      lineGraph_adj_iff_exists.mpr ⟨by decide, 1, by decide, by decide⟩⟩
  · exact .inl (by simp)
  · exact .inr ⟨middleEdge, by simp,
      lineGraph_adj_iff_exists.mpr ⟨by decide, 2, by decide, by decide⟩⟩

example : ∃ M : P.Subgraph, Maximal Subgraph.IsMatching M ∧ firstEdge.val ∈ M.edgeSet ∧
    lastEdge.val ∈ M.edgeSet ∧ M.edgeSet.ncard = 2 := by
  classical
  let D : Finset P.edgeSet := {firstEdge, middleEdge}
  have dom : P.lineGraph.IsDominating D := by
    intro e; obtain m | ⟨f, hf, adj⟩ := coversMiddle e
    · exact .inl (by simpa [D] using (Or.inr (mem_singleton.mp m) : e = firstEdge ∨ e = middleEdge))
    · exact .inr ⟨f, mem_insert_of_mem hf, adj⟩
  obtain ⟨M, maxM, sub, small⟩ := P.exists_maximal_matching_of_edge_dominating
    (I := {firstEdge}) dom (by simp [D]) (by simp [isIndepSet_iff])
  have first : firstEdge.val ∈ M.edgeSet := sub ⟨firstEdge, by simp, rfl⟩
  have last : lastEdge.val ∈ M.edgeSet := by
    obtain he | ⟨f, hf, adj⟩ := (maxM.1.maximal_iff_edge_dominating.mp maxM) lastEdge
    · exact he
    rcases edges f with rfl | rfl | rfl
    · obtain ⟨_, x, hx, hy⟩ := lineGraph_adj_iff_exists.mp adj
      exact False.elim ((by decide : ¬∃ x, x ∈ firstEdge.val ∧ x ∈ lastEdge.val) ⟨x, hx, hy⟩)
    · have eq : (0 : Fin 4) = 2 := maxM.1.eq_of_adj_left (show M.Adj 0 1 from first).symm hf
      exact False.elim ((by decide : (0 : Fin 4) ≠ 2) eq)
    · exact hf
  have pair : {firstEdge.val, lastEdge.val} ⊆ M.edgeSet :=
    Set.insert_subset first (Set.singleton_subset_iff.mpr last)
  have low := Set.ncard_le_ncard pair
  have e : firstEdge.val ≠ lastEdge.val := by decide
  have sz : D.card = 2 := by simp [D, show firstEdge ≠ middleEdge by decide]
  rw [Set.ncard_pair e] at low
  have hsmall := (Set.encard_le_coe_iff_finite_ncard_le.mp small).2
  exact ⟨M, maxM, first, last, (hsmall.trans_eq sz).antisymm low⟩

-- The edge domination number 1 is the minimum over maximal matchings, even though the
-- maximal matching containing both end edges has size 2.
open Classical in
example : sInf {k | ∃ M : P.Subgraph, Maximal Subgraph.IsMatching M ∧ M.edgeSet.ncard = k} = 1 := by
  classical
  rw [← P.lineGraph_dominationNumber_eq_min_maximal_matching]
  have upper := P.lineGraph.dominationNumber_le_card coversMiddle
  obtain ⟨D, size, dom⟩ := P.lineGraph.exists_dominationNumber_eq_card
  have h : D.Nonempty := by
    obtain mem | ⟨f, hf, _⟩ := dom middleEdge
    · exact ⟨_, mem⟩
    · exact ⟨f, hf⟩
  have := card_pos.mpr h; rw [card_singleton] at upper; omega

-- Equality of the two numbers alone does not characterize claw-free graphs. The claw
-- itself has both minima 1, but insisting on a leaf forces all three leaves.
private abbrev claw := starGraph (0 : Fin 4)

example : claw.dominationNumber = 1 ∧ claw.indepDominationNumber = 1 ∧
    ¬∃ S : Finset (Fin 4), 1 ∈ S ∧ S.card ≤ 2 ∧ claw.IsIndepDominating S := by
  have one : claw.IsIndepDominating ({0} : Finset (Fin 4)) :=
    ⟨(by decide : independent claw {0}), (by decide : dominates claw {0})⟩
  have hi := claw.dominationNumber_le_card one.2
  have hj := claw.indepDominationNumber_le_card one
  obtain ⟨S, size, dom⟩ := claw.exists_dominationNumber_eq_card
  obtain ⟨T, count, _, dt⟩ := claw.exists_indepDominationNumber_eq_card
  have pos := (by decide : ∀ A : Finset (Fin 4), dominates claw A → 0 < A.card)
  have := pos S dom; have := pos T dt; rw [card_singleton] at hi hj
  refine ⟨by omega, by omega, ?_⟩
  rintro ⟨A, a, small, ind, covers⟩
  exact (by decide +kernel : ∀ A : Finset (Fin 4), 1 ∈ A → A.card ≤ 2 → independent claw A →
    ¬dominates claw A) A a small ind covers

-- Every edge of the infinite star meets the chosen spoke. The bound must yield a finite
-- matching even on this host, and retaining the spoke forces the matching size to be one.
private abbrev infiniteStar := starGraph (0 : ℕ)
private def spoke : infiniteStar.edgeSet := ⟨s(0, 1), starGraph_adj.mpr ⟨by decide, .inl rfl⟩⟩

private lemma center_mem (e : infiniteStar.edgeSet) : (0 : ℕ) ∈ e.val := by
  obtain ⟨⟨u, v⟩, he⟩ := e
  have h : infiniteStar.Adj u v := he
  rcases (starGraph_adj.mp h).2 with h | h <;> simp [h]

example : ∃ M : infiniteStar.Subgraph, Maximal Subgraph.IsMatching M ∧
    spoke.val ∈ M.edgeSet ∧ M.edgeSet.Finite ∧ M.edgeSet.ncard = 1 := by
  classical
  let D : Finset infiniteStar.edgeSet := {spoke}
  have dom : infiniteStar.lineGraph.IsDominating D := by
    intro e; by_cases eq : e = spoke
    · exact .inl (by simp [D, eq])
    · exact .inr ⟨spoke, by simp [D], lineGraph_adj_iff_exists.mpr
        ⟨Ne.symm eq, 0, center_mem spoke, center_mem e⟩⟩
  obtain ⟨M, hM, sub, size⟩ := infiniteStar.exists_maximal_matching_of_edge_dominating
    (I := D) dom Subset.rfl (by simp [D, isIndepSet_iff])
  have he : spoke.val ∈ M.edgeSet := sub ⟨spoke, by simp [D], rfl⟩
  obtain ⟨fin, hi⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp size
  refine ⟨M, hM, he, fin, (by simpa [D] using hi : M.edgeSet.ncard ≤ 1).antisymm ?_⟩
  simpa using (Set.ncard_le_ncard (Set.singleton_subset_iff.mpr he) fin)
