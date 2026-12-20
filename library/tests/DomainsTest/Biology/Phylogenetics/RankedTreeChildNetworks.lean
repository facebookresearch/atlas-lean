/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.RankedTreeChildNetworks

/-! Tests for ranked tree-child networks: the numbers $T_\ell$ and the profile weights for small
$\ell$, the numbers of backward events, the backward construction on two and three leaves, and
two leaf-labelled ranked tree-child networks with their profiles: a cherry on two labelled leaves
and a network with one reticulation event on three labelled leaves, each built by the backward
construction up to isomorphism. -/

namespace DomainsTest.Biology.Phylogenetics.RankedTreeChildNetworks

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open Domains.Biology.Phylogenetics.RankedTreeChildNetworks
open Digraph.SecondNeighborhood (outDegree)
open MathlibExt.Biology.PopulationGenetics.Coalescent (LineagePair)
open Finset

/-! ### The numbers of ranked trees and the profile weights -/

example : rankedTreeCount 2 = 1 := by decide
example : rankedTreeCount 3 = 3 := by decide
example : rankedTreeCount 4 = 18 := by decide

/- For three leaves the profiles $(1, 1)$ and $(1, 0)$ have weight $1$ and the profiles starting
with $0$ have weight $0$; for four leaves the profile $(1, 0, 0)$ has weight $1 \cdot 1 \cdot 2$. -/
example : profileWeight ![true, true] = 1 := by decide
example : profileWeight ![true, false] = 1 := by decide
example : profileWeight ![false, true] = 0 := by decide
example : profileWeight ![true, false, false] = 2 := by decide

/- With three leaves the weights sum to $2! = 2$, giving $2 \cdot T_3 = 6$ in all. -/
example : (∑ q : Fin 2 → Bool, profileWeight q) * rankedTreeCount 3 = 6 := by
  rw [sum_profileWeight]
  decide

/- The profiles of length $3$ with one entry $1$ have weights summing to ${3 \brack 1} = 2$. -/
example : ∑ q : Fin 3 → Bool with #{k | q k} = 1, profileWeight q = 2 := by
  rw [sum_profileWeight_of_card_eq]
  decide

/-! ### The backward construction -/

/- With $n$ lineages there are $\binom{n}{2} + n \binom{n-1}{2} = (n - 1)\binom{n}{2}$ events, and
the sequences of events for three and four leaves are as many as $C_3 = 6$ and $C_4 = 108$. -/
example : Fintype.card (BackwardEvent 3) = 6 := by decide
example : Fintype.card (BackwardEvent 4) = 18 := by decide
example : Fintype.card (BackwardEvents 3) = 6 := by decide
example : Fintype.card (BackwardEvents 4) = 108 := by decide

/-- The pair of the first two of `n ≥ 2` lineages. -/
private def firstPair (n : ℕ) (hn : 2 ≤ n) : LineagePair n :=
  ⟨{⟨0, by omega⟩, ⟨1, by omega⟩}, card_pair (by simp [Fin.ext_iff])⟩

/-- Two leaves: the coalescence of the two lineages. -/
private def twoLeafEvents : BackwardEvents 2 := fun j => .inl (firstPair _ (by have := j.2; omega))

example : (backwardNetwork twoLeafEvents).size = 3 := by decide
example : ((backwardNetwork twoLeafEvents).root : ℕ) = 2 := by decide
example : (backwardRun twoLeafEvents).2.2.1 = [(2, 0), (2, 1)] := by decide
example : (backwardNetwork twoLeafEvents).rank ⟨2, by decide⟩ = 1 := by decide

/-- Three leaves: lineage `2` is the hybrid of a reticulation with lineages `0` and `1`, whose two
new lineages then coalesce. -/
private def threeLeafEvents : BackwardEvents 3 := fun j =>
  if hj : (j : ℕ) = 0 then
    .inr ⟨⟨2, by omega⟩, ⟨{⟨0, by omega⟩, ⟨1, by omega⟩}, card_pair (by simp [Fin.ext_iff]),
      by simp [Fin.ext_iff]⟩⟩
  else .inl (firstPair _ (by have := j.2; omega))

/- The reticulation creates the vertices `3`, `4` (rank 2) and `5` (the reticulation vertex, rank
2); the coalescence creates the root `6` (rank 1): seven vertices in all. -/
example : (backwardNetwork threeLeafEvents).size = 7 := by decide
example : (backwardRun threeLeafEvents).2.2.1 =
    [(6, 3), (6, 4), (3, 0), (3, 5), (4, 1), (4, 5), (5, 2)] := by decide
example : ((backwardNetwork threeLeafEvents).rank ⟨5, by decide⟩,
    (backwardNetwork threeLeafEvents).rank ⟨6, by decide⟩) = (2, 1) := by decide

/-! ### A cherry on two labelled leaves -/

/-- The graph of the cherry: the root `2` with the leaves `0` and `1` as children. -/
private def cherryGraph : Digraph (Fin 3) := ⟨fun u v => u = 2 ∧ v ≠ 2⟩

private instance instDecidableRelCherryGraphAdj : DecidableRel cherryGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (u = 2 ∧ v ≠ 2))

/-- The ranks of the cherry: `1` at the root `2`, `0` at the leaves `0` and `1`. -/
private def cherryRank (v : Fin 3) : ℕ := (v : ℕ) / 2

/-- The cherry on two labelled leaves. -/
private def cherry : RankedLeafLabelledDigraph 2 :=
  { size := 3, graph := cherryGraph, root := 2, leaf := Fin.castSucc, rank := cherryRank }

private theorem cherryGraph_outDegree (v : Fin 3) :
    outDegree cherryGraph v = if v = 2 then 2 else 0 := by
  change Set.ncard {w | cherryGraph.Adj v w} = _
  rw [Set.ncard_eq_toFinset_card']
  fin_cases v <;> decide

private theorem cherryGraph_inDegree (v : Fin 3) :
    inDegree cherryGraph v = if v = 2 then 0 else 1 := by
  change Nat.card {u // cherryGraph.Adj u v} = _
  rw [Nat.card_eq_fintype_card]
  fin_cases v <;> decide

/-- A vertex of the cherry with a child is its root. -/
private theorem eq_two_of_outDegree_ne_zero {v : Fin 3} (hv : outDegree cherryGraph v ≠ 0) :
    v = 2 := by
  by_contra h
  apply hv
  simp [cherryGraph_outDegree, h]

/-- From a vertex without children a directed path reaches only that vertex. -/
private theorem cherryGraph_reflTransGen {b c : Fin 3}
    (h : Relation.ReflTransGen cherryGraph.Adj b c) (hb : b ≠ 2) : c = b := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨d, hbd, -⟩
  · rfl
  · exact absurd hbd.1 hb

/-- The cherry is a leaf-labelled ranked tree-child network. -/
theorem isRTCN_cherry : IsRTCN cherry := by
  change IsLeafLabelledTreeChild ⟨3, cherryGraph, 2, Fin.castSucc⟩ ∧
    IsRanking cherryGraph cherryRank
  refine ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, Fin.castSucc_injective 2, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine Digraph.IsTopologicalOrder.isAcyclic (σ := Fin.revPerm) ?_
    unfold Digraph.IsTopologicalOrder
    decide
  · intro v
    by_cases hv : v = 2
    · subst hv
      exact .refl
    · exact .single ⟨rfl, hv⟩
  · rw [cherryGraph_inDegree]
    rfl
  · rw [cherryGraph_outDegree]
    rfl
  · intro v hv
    fin_cases v <;> simp_all [cherryGraph_inDegree, cherryGraph_outDegree]
  · intro v hv
    obtain rfl := eq_two_of_outDegree_ne_zero hv
    refine ⟨0, by decide, ?_⟩
    rw [IsReticulation, cherryGraph_inDegree]
    decide
  · intro v
    rw [cherryGraph_outDegree]
    fin_cases v
    · exact iff_of_true (by decide) ⟨0, rfl⟩
    · exact iff_of_true (by decide) ⟨1, rfl⟩
    · refine iff_of_false (by decide) ?_
      rintro ⟨i, hi⟩
      exact (Fin.castSucc_lt_last i).ne hi
  · intro v
    fin_cases v <;> simp [cherryGraph_outDegree, cherryRank]
  · intro u v hu hv
    obtain rfl := eq_two_of_outDegree_ne_zero hu
    obtain rfl := eq_two_of_outDegree_ne_zero hv
    exact iff_of_true rfl (Or.inl rfl)
  · rintro u v - hv ⟨a, b, -, hab, -, hbv⟩
    obtain rfl := eq_two_of_outDegree_ne_zero hv
    exact absurd (cherryGraph_reflTransGen hbv hab.2).symm hab.2
  · intro v k hk hkv
    refine ⟨2, ?_⟩
    have : cherryRank v ≤ 1 := by fin_cases v <;> decide
    change cherryRank 2 = k
    have h2 : cherryRank 2 = 1 := rfl
    omega

private instance instDecidableRelCherryAdj : DecidableRel cherry.graph.Adj :=
  instDecidableRelCherryGraphAdj

/- The backward construction on two leaves builds the cherry, up to isomorphism. -/
example : (backwardNetwork twoLeafEvents).Iso cherry :=
  ⟨finCongr (by decide), by decide, by decide, by decide, by decide⟩

/- The cherry has one branching: its profile is $(1)$. -/
example : profile cherryRank 1 = ![true] := by
  ext k
  fin_cases k
  simp only [profile, Matrix.cons_val_fin_one, decide_eq_true_eq]
  rw [Nat.card_eq_fintype_card]
  decide

/-! ### A reticulation on three labelled leaves -/

/-- The graph built by the backward construction on three leaves with a reticulation: the root `6`
has the children `3` and `4`, which have the leaves `0` and `1` and the common child `5`, the
reticulation vertex, whose child is the leaf `2`. -/
private def retGraph : Digraph (Fin 7) :=
  ⟨fun u v => ((u : ℕ), (v : ℕ)) ∈ [(6, 3), (6, 4), (3, 0), (3, 5), (4, 1), (4, 5), (5, 2)]⟩

private instance instDecidableRelRetGraphAdj : DecidableRel retGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (((u : ℕ), (v : ℕ)) ∈
    [(6, 3), (6, 4), (3, 0), (3, 5), (4, 1), (4, 5), (5, 2)]))

/-- The ranks: `1` at the root, `2` at the vertices of the reticulation event, `0` at the leaves. -/
private def retRank : Fin 7 → ℕ := ![0, 0, 0, 2, 2, 2, 1]

/-- The network with a reticulation on three labelled leaves. -/
private def retNetwork : RankedLeafLabelledDigraph 3 :=
  { size := 7, graph := retGraph, root := 6, leaf := Fin.castLE (by norm_num), rank := retRank }

private theorem retGraph_outDegree (v : Fin 7) :
    outDegree retGraph v = ![0, 0, 0, 2, 2, 1, 2] v := by
  change Set.ncard {w | retGraph.Adj v w} = _
  rw [Set.ncard_eq_toFinset_card']
  fin_cases v <;> decide

private theorem retGraph_inDegree (v : Fin 7) : inDegree retGraph v = ![1, 1, 1, 1, 1, 2, 0] v := by
  change Nat.card {u // retGraph.Adj u v} = _
  rw [Nat.card_eq_fintype_card]
  fin_cases v <;> decide

/-- The network with a reticulation is a leaf-labelled ranked tree-child network. -/
theorem isRTCN_retNetwork : IsRTCN retNetwork := by
  change IsLeafLabelledTreeChild ⟨7, retGraph, 6, Fin.castLE (by norm_num)⟩ ∧
    IsRanking retGraph retRank
  -- the depth of a vertex increases along every edge
  have hdepth : ∀ a b, retGraph.Adj a b → (![2, 2, 3, 1, 1, 2, 0] : Fin 7 → ℕ) a <
      (![2, 2, 3, 1, 1, 2, 0] : Fin 7 → ℕ) b := by decide
  -- the ranks, with `3` at the leaves, do not decrease along edges and increase along tree edges
  have hle : ∀ a b, retGraph.Adj a b → (![3, 3, 3, 2, 2, 2, 1] : Fin 7 → ℕ) a ≤
      (![3, 3, 3, 2, 2, 2, 1] : Fin 7 → ℕ) b := by decide
  have hlt : ∀ a b, retGraph.Adj a b → ![1, 1, 1, 1, 1, 2, 0] b ≠ 2 →
      (![3, 3, 3, 2, 2, 2, 1] : Fin 7 → ℕ) a < (![3, 3, 3, 2, 2, 2, 1] : Fin 7 → ℕ) b := by decide
  refine ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, Fin.castLE_injective (by norm_num), ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have := Relation.TransGen.lift (p := (· < ·)) ![2, 2, 3, 1, 1, 2, 0] hdepth v v hv
    rw [Relation.transGen_eq_self] at this
    exact lt_irrefl _ this
  · intro v
    have h63 : retGraph.Adj 6 3 := by decide
    have h64 : retGraph.Adj 6 4 := by decide
    have h30 : retGraph.Adj 3 0 := by decide
    have h35 : retGraph.Adj 3 5 := by decide
    have h41 : retGraph.Adj 4 1 := by decide
    have h52 : retGraph.Adj 5 2 := by decide
    fin_cases v
    · exact (Relation.ReflTransGen.single h63).tail h30
    · exact (Relation.ReflTransGen.single h64).tail h41
    · exact ((Relation.ReflTransGen.single h63).tail h35).tail h52
    · exact .single h63
    · exact .single h64
    · exact (Relation.ReflTransGen.single h63).tail h35
    · exact .refl
  · rw [retGraph_inDegree]
    rfl
  · rw [retGraph_outDegree]
    rfl
  · intro v
    rw [retGraph_inDegree, retGraph_outDegree]
    revert v
    decide
  · intro v
    simp only [IsReticulation, retGraph_inDegree, retGraph_outDegree]
    revert v
    decide
  · intro v
    rw [retGraph_outDegree]
    revert v
    decide
  · intro v
    rw [retGraph_outDegree]
    revert v
    decide
  · intro u v
    simp only [SameEvent, IsReticulation, retGraph_inDegree, retGraph_outDegree]
    revert u v
    decide
  · rintro u v hu hv ⟨a, b, hua, hab, hb, hbv⟩
    rw [IsReticulation, retGraph_inDegree] at hb
    have h1 : (![3, 3, 3, 2, 2, 2, 1] : Fin 7 → ℕ) u ≤ ![3, 3, 3, 2, 2, 2, 1] a := by
      have := Relation.ReflTransGen.lift (p := (· ≤ ·)) ![3, 3, 3, 2, 2, 2, 1] hle u a hua
      rwa [Relation.reflTransGen_eq_self] at this
    have h2 : (![3, 3, 3, 2, 2, 2, 1] : Fin 7 → ℕ) b ≤ ![3, 3, 3, 2, 2, 2, 1] v := by
      have := Relation.ReflTransGen.lift (p := (· ≤ ·)) ![3, 3, 3, 2, 2, 2, 1] hle b v hbv
      rwa [Relation.reflTransGen_eq_self] at this
    have h3 := hlt a b hab hb
    rw [retGraph_outDegree] at hu hv
    have key : ∀ w, (![0, 0, 0, 2, 2, 1, 2] : Fin 7 → ℕ) w ≠ 0 →
        (![3, 3, 3, 2, 2, 2, 1] : Fin 7 → ℕ) w = retRank w := by decide
    rw [← key u hu, ← key v hv]
    omega
  · intro v k hk hkv
    have hv : retRank v ≤ 2 := (by decide : ∀ w, retRank w ≤ 2) v
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · exact ⟨6, rfl⟩
    · exact ⟨3, rfl⟩

private instance instDecidableRelRetNetworkAdj : DecidableRel retNetwork.graph.Adj :=
  instDecidableRelRetGraphAdj

/- The backward construction with a reticulation on three leaves builds this network. -/
example : (backwardNetwork threeLeafEvents).Iso retNetwork :=
  ⟨finCongr (by decide), by decide, by decide, by decide, by decide⟩

/- Its profile is $(1, 0)$: a branching, then a reticulation event. -/
example : profile retRank 2 = ![true, false] := by
  ext k
  fin_cases k <;> simp only [profile, Nat.card_eq_fintype_card] <;> decide

end DomainsTest.Biology.Phylogenetics.RankedTreeChildNetworks
