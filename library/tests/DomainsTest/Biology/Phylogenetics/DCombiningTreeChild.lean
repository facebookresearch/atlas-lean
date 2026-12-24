/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.DCombiningTreeChild

/-!
# Tests for one-component d-combining tree-child networks

* The path graph with one edge, a root `0` whose only child is the leaf `1`, is a one-component
  $d$-combining tree-child network for every $d \ge 2$, without reticulations, with
  $2 = 2 \cdot 1 + d \cdot 0$ vertices. Its longest root-to-leaf path has one edge, so its class
  has Sackin index $1$, and it makes $\mathrm{OTC}^{(2)}_{1,0}$ positive.
* A bicombining network with two leaves and one reticulation followed by a leaf is one-component,
  with $6 = 2 \cdot 2 + 2 \cdot 1$ vertices.
* A bicombining network with three leaves whose reticulation is followed by a tree vertex is
  tree-child but not one-component.
* The deficit probabilities vanish beyond the number of leaves, and the Bessel distribution has
  positive mass at `0`.
-/

namespace Domains.Biology.Phylogenetics.DCombiningTreeChild.Tests

open Domains.Biology.Phylogenetics.DCombiningTreeChild
open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts (inDegree leafCount LeafLabelled)
open Digraph.SecondNeighborhood (outDegree)
open scoped Nat

/-! ### Degrees and acyclicity of small networks -/

private theorem inDegree_eq_card {m : ℕ} (G : Digraph (Fin m)) [DecidableRel G.Adj] (v : Fin m) :
    inDegree G v = (Finset.univ.filter fun u => G.Adj u v).card :=
  Nat.card_eq_fintype_card.trans (Fintype.card_subtype _)

private theorem outDegree_eq_card {m : ℕ} (G : Digraph (Fin m)) [DecidableRel G.Adj] (v : Fin m) :
    outDegree G v = (Finset.univ.filter fun w => G.Adj v w).card := by
  have h : Digraph.SecondNeighborhood.outNeighborhood G v =
      ↑(Finset.univ.filter fun w => G.Adj v w) := by
    ext w
    simp [Digraph.SecondNeighborhood.outNeighborhood]
  rw [outDegree, h, Set.ncard_coe_finset]

/-- A graph on `Fin m` whose edges increase the vertex has no directed cycle: the identity is a
topological order. -/
private theorem isAcyclic_of_adj_lt {m : ℕ} {G : Digraph (Fin m)}
    (h : ∀ u v, G.Adj u v → u < v) : G.IsAcyclic :=
  Digraph.IsTopologicalOrder.isAcyclic (σ := finCongr (Fintype.card_fin m).symm)
    fun u v huv => h u v huv

/-! ### The path graph with one edge -/

private theorem path_inDegree (v : Fin 2) :
    inDegree (Digraph.pathGraph 1) v = if v = 1 then 1 else 0 := by
  rw [inDegree_eq_card]
  fin_cases v <;> decide

private theorem path_outDegree (v : Fin 2) :
    outDegree (Digraph.pathGraph 1) v = if v = 0 then 1 else 0 := by
  rw [outDegree_eq_card]
  fin_cases v <;> decide

private theorem path_not_isReticulation {d : ℕ} (hd : 2 ≤ d) (v : Fin 2) :
    ¬ IsReticulation d (Digraph.pathGraph 1) v := by
  rintro ⟨h, -⟩
  rw [path_inDegree] at h
  split_ifs at h <;> omega

/-- The path graph with one edge is a one-component $d$-combining tree-child network. -/
private theorem path_isOneComponent {d : ℕ} (hd : 2 ≤ d) :
    IsOneComponent d (Digraph.pathGraph 1) 0 := by
  refine ⟨⟨⟨Digraph.pathGraph_isAcyclic 1, by simp [path_inDegree], by simp [path_outDegree],
    fun v hv => ?_⟩, fun v hv => ?_⟩, fun v _ h _ => absurd h (path_not_isReticulation hd v)⟩
  · have hv1 : v = 1 := by fin_cases v <;> simp_all
    subst hv1
    exact Or.inl ⟨by simp [path_inDegree], Or.inl (by simp [path_outDegree])⟩
  · have hv0 : v = 0 := by
      by_contra h
      exact hv (by simp [path_outDegree, h])
    subst hv0
    exact ⟨1, rfl, path_not_isReticulation hd 1⟩

private theorem path_reticulationCount {d : ℕ} (hd : 2 ≤ d) :
    reticulationCount d (Digraph.pathGraph 1) = 0 := by
  rw [reticulationCount, Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨v, hv⟩ => path_not_isReticulation hd v hv⟩

/-- Its two vertices are twice its one leaf. -/
example {d : ℕ} (hd : 2 ≤ d) : leafCount (Digraph.pathGraph 1) = 1 := by
  have h := card_eq_of_isNetwork (path_isOneComponent hd).1.1
  rw [path_reticulationCount hd, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  omega

/-- The only path from the root to the leaf is `[0, 1]`. -/
private theorem path_pathsBetween : (Digraph.pathGraph 1).pathsBetween 0 1 = {[0, 1]} := by
  ext p
  rw [Digraph.mem_pathsBetween, Finset.mem_singleton]
  constructor
  · rintro ⟨hc, -, hh, hl⟩
    match p, hc, hh, hl with
    | [], _, hh, _ => simp at hh
    | [a], _, hh, hl =>
      simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
      exact absurd (hh.symm.trans hl) (by decide)
    | [a, b], _, hh, hl =>
      simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.some.injEq] at hh hl
      rw [hh, hl]
    | a :: b :: c :: _, hc, _, _ =>
      have hab := (List.isChain_cons_cons.mp hc).1
      have hbc := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hc).2).1
      simp only [Digraph.pathGraph] at hab hbc
      have := c.isLt
      omega
  · rintro rfl
    exact ⟨by simp [List.isChain_cons_cons, Digraph.pathGraph], by decide, rfl, rfl⟩

/-- Its longest path from the root to the leaf has one edge. -/
private theorem path_longestPath : longestPath (Digraph.pathGraph 1) 0 1 = 1 := by
  rw [longestPath, path_pathsBetween, Finset.sup_singleton]
  rfl

/-- The path graph with one edge, presented with its root `0` and its leaf `1`. -/
private def pathPresentation : Presentation 2 1 0 :=
  ⟨⟨(Digraph.pathGraph 1, 0, fun _ => 1), fun _ _ _ => Subsingleton.elim _ _, fun v => by
    rw [path_outDegree]
    fin_cases v <;> simp⟩, path_isOneComponent le_rfl, path_reticulationCount le_rfl⟩

/-- Its class has Sackin index $1$. -/
example : classSackinIndex (Quot.mk _ pathPresentation) = 1 := by
  change sackinIndex pathPresentation.val = 1
  simp only [sackinIndex, Finset.univ_unique, Finset.sum_singleton]
  exact path_longestPath

private instance instFiniteLeafLabelled {m ℓ : ℕ} : Finite (LeafLabelled m ℓ) := by
  unfold LeafLabelled
  infer_instance

/-- There is a one-component bicombining tree-child network with one leaf. -/
example : 0 < oneComponentCount 2 1 0 :=
  have : Nonempty (NetworkClass 2 1 0) := ⟨Quot.mk _ pathPresentation⟩
  Nat.card_pos

/-! ### A network with one reticulation -/

/-- The edges of a bicombining network with two leaves: the root `0`, the tree vertices `1` and
`2`, the reticulation `3` with parents `1` and `2`, and the leaves `4` and `5`. -/
private def oneRetEdges : List (ℕ × ℕ) := [(0, 1), (1, 2), (1, 3), (2, 3), (2, 4), (3, 5)]

private def oneRet : Digraph (Fin 6) where
  Adj u v := ((u : ℕ), (v : ℕ)) ∈ oneRetEdges

private instance instDecidableRelOneRetAdj : DecidableRel oneRet.Adj := fun u v =>
  inferInstanceAs (Decidable (((u : ℕ), (v : ℕ)) ∈ oneRetEdges))

/-- It is a one-component bicombining tree-child network. -/
private theorem oneRet_isOneComponent : IsOneComponent 2 oneRet 0 := by
  refine ⟨⟨⟨isAcyclic_of_adj_lt (by decide), ?_, ?_, ?_⟩, ?_⟩, ?_⟩ <;>
    simp only [IsReticulation, inDegree_eq_card, outDegree_eq_card] <;> decide

/-- Its only reticulation is `3`. -/
private theorem oneRet_reticulationCount : reticulationCount 2 oneRet = 1 := by
  have h3 : ∀ v : Fin 6, IsReticulation 2 oneRet v ↔ v = 3 := by
    simp only [IsReticulation, inDegree_eq_card, outDegree_eq_card]
    decide
  rw [reticulationCount, Nat.card_eq_one_iff_exists]
  exact ⟨⟨3, (h3 3).mpr rfl⟩, fun ⟨v, hv⟩ => Subtype.ext ((h3 v).mp hv)⟩

/-- Its six vertices are twice its two leaves plus twice its one reticulation. -/
example : leafCount oneRet = 2 := by
  have h := card_eq_of_isNetwork oneRet_isOneComponent.1.1
  rw [oneRet_reticulationCount, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  omega

/-! ### A tree-child network that is not one-component -/

/-- The edges of a bicombining network with three leaves: the root `0`, the tree vertices `1` and
`2`, the reticulation `3` with parents `1` and `2`, the leaf `4`, the tree vertex `5` below the
reticulation, and its leaves `6` and `7`. -/
private def twoCompEdges : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (1, 3), (2, 3), (2, 4), (3, 5), (5, 6), (5, 7)]

private def twoComp : Digraph (Fin 8) where
  Adj u v := ((u : ℕ), (v : ℕ)) ∈ twoCompEdges

private instance instDecidableRelTwoCompAdj : DecidableRel twoComp.Adj := fun u v =>
  inferInstanceAs (Decidable (((u : ℕ), (v : ℕ)) ∈ twoCompEdges))

/-- It is tree-child, but its reticulation is followed by a tree vertex. -/
example : IsTreeChild 2 twoComp 0 ∧ ¬ IsOneComponent 2 twoComp 0 := by
  refine ⟨⟨⟨isAcyclic_of_adj_lt (by decide), ?_, ?_, ?_⟩, ?_⟩, fun h => ?_⟩
  · rw [inDegree_eq_card]; decide
  · rw [outDegree_eq_card]; decide
  · simp only [inDegree_eq_card, outDegree_eq_card]; decide
  · simp only [IsReticulation, inDegree_eq_card, outDegree_eq_card]; decide
  · have h5 := h.2 3 5 (by simp only [IsReticulation, inDegree_eq_card, outDegree_eq_card]; decide)
      (by decide)
    rw [outDegree_eq_card] at h5
    exact absurd h5 (by decide)

/-! ### Probabilities -/

/-- The deficit probabilities vanish beyond the number of leaves. -/
example (d : ℕ) : deficitProb d 3 5 = 0 := by
  simp [deficitProb]

/-- The Bessel distribution `Bessel(1, 2)` has positive mass at `0`. -/
example : 0 < 1 / (MetaMathlibExt.modifiedBesselI 1 2 * (0 : ℕ)! * ((0 : ℕ) + 1)!) := by
  have := modifiedBesselI_one_two_pos
  simp only [Nat.factorial_zero, Nat.cast_one, zero_add, Nat.factorial_one, mul_one]
  positivity

end Domains.Biology.Phylogenetics.DCombiningTreeChild.Tests
