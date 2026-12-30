/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Antichain
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.SimpleGraph.PerfectElimination
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Atoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Down-set graphs and path alignment for rejecting regulatory network models

A finite poset $(P, <)$, such as the order of observed extrema of gene products, has a *down-set
graph*: its vertices are the down-sets (order ideals, `LowerSet P`) of $P$ and its edges add one
element, which are exactly the covering relations $s \lessdot t$ of the lattice of down-sets
(`LowerSet.covBy_iff_exists_insert` in `MathlibExt.Combinatorics.Poset.LinearExtensionHassePath`).
Its root-to-leaf paths are in bijection with the linear extensions of $<$, which is
`LowerSet.linearExtensionListsEquivHassePaths`. This file proves that the down-set graph of a finite
poset is acyclic with unique root $\emptyset$ and unique leaf $P$, that matching paths in two
labelled directed graphs are found by reachability in their product (alignment) graph, whose size
is bounded by the products of the vertex and edge counts, and that when the incomparability graph
of a nonempty finite poset is chordal and its antichains have at most $d$ elements, the down-set
graph has at most $2^d |P|$ vertices. The running-time claims are not formalized.

## Conventions

- The down-set graph of `P` is `LowerSet P` with an edge `s → t` exactly when `s ⋖ t`.
- A path of a labelled graph on `V` is a map `p : Fin (n + 1) → V` with an edge from each `p i` to
  the next; vertices may repeat. Edge labels are a function of the pair of endpoints.
- In the alignment theorems the edges of the two graphs are given by `adj` and `adj'`, the vertex
  labels $\ell(v)$ and $\ell'(v')$ are `lv v` and `lv' v'`, the edge labels $\ell(uv)$ and
  $\ell'(u'v')$ are `le u v` and `le' u' v'`, and $\sim$ is `rel`.
- The incomparability graph of `P` is `SimpleGraph.fromRel` of incomparability, and chordal means
  `SimpleGraph.IsChordal`: the graph has a perfect elimination order.

## Main results

* `lowerSet_covBy_acyclic_root_leaf`: the down-set graph is acyclic, with unique root and leaf.
* `exists_matching_paths_iff_reflTransGen`: matching paths exist exactly when the start labels
  match and the end pair is reachable from the start pair in the alignment graph.
* `card_alignment_le`: the alignment graph has at most $|V||V'|$ vertices and $|E||E'|$ edges.
* `card_lowerSet_le_of_isChordal`: a chordal incomparability graph and antichains of at most $d$
  elements give at most $2^d |P|$ down-sets, for nonempty $P$.

## References

* [B. Cummins, T. Gedeon, S. Harker and K. Mischaikow, *Model Rejection and Parameter Reduction
  via Time Series* (Theorems 2.5, 2.10 and 3.8 and Propositions 2.12–2.14 and
  2.17)][cummins2018model] (not read; unverified)
-/

public section

namespace Domains.Biology.SystemsBiology.PatternMatchingRejection

open Finset

section DownSetGraph

variable {P : Type*} [PartialOrder P]

/-- **The down-set graph is acyclic, with unique root and unique leaf.** Let $P$ be a finite
partially ordered set. The down-set graph of $P$ has as vertices the down-sets of $P$ and an edge
$s \to t$ exactly when $t$ covers $s$ in the lattice of down-sets, that is, when $t$ adds one
element to $s$. This graph has no directed cycle; the empty down-set $\emptyset$ is the only vertex
with no incoming edge (the root), and $P$ is the only vertex with no outgoing edge (the leaf).

Source: Derived here from the repository page
[Pattern-matching rejection of regulatory network models](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/time-series-model-rejection-for-regulatory-networks/pattern-matching-rejection-of-regulatory-network-models.md),
which credits [B. Cummins, T. Gedeon, S. Harker and K. Mischaikow, *Model Rejection and Parameter
Reduction via Time Series* (Theorems 2.5, 2.10 and 3.8 and Propositions 2.12–2.14 and
2.17)][cummins2018model] (not read; unverified). -/
theorem lowerSet_covBy_acyclic_root_leaf [Finite P] :
    (∀ s : LowerSet P, ¬ Relation.TransGen (· ⋖ ·) s s) ∧
      (∀ t : LowerSet P, (∀ s, ¬ s ⋖ t) ↔ t = ⊥) ∧
      (∀ s : LowerSet P, (∀ t, ¬ s ⋖ t) ↔ s = ⊤) := by
  have : Finite (LowerSet P) := Finite.of_injective (fun s : LowerSet P => (s : Set P))
    SetLike.coe_injective
  refine ⟨fun s h => ?_, fun t => ⟨fun h => ?_, ?_⟩, fun s => ⟨fun h => ?_, ?_⟩⟩
  · have hlt : ∀ a b : LowerSet P, Relation.TransGen (· ⋖ ·) a b → a < b := by
      intro a b hab
      induction hab with
      | single hc => exact hc.lt
      | tail _ hc ih => exact ih.trans hc.lt
    exact lt_irrefl s (hlt s s h)
  · by_contra hne
    obtain ⟨x, -, hx⟩ := exists_le_covBy_of_lt (bot_lt_iff_ne_bot.2 hne)
    exact h x hx
  · rintro rfl s hs
    exact not_lt_bot hs.lt
  · by_contra hne
    obtain ⟨x, hx, -⟩ := exists_covBy_le_of_lt (lt_top_iff_ne_top.2 hne)
    exact h x hx
  · rintro rfl t ht
    exact not_top_lt ht.lt

end DownSetGraph

section Alignment

variable {V V' Λ Λ' : Type*}

/-- **Matching paths are found by reachability in the alignment graph.** Let $G$ and $G'$ be
directed graphs on vertex sets $V$ and $V'$ whose vertices and edges carry labels in sets $\Sigma$
and $\Sigma'$: each vertex $v$ of $G$ has a label $\ell(v) \in \Sigma$ and each edge $uv$ of $G$ a
label $\ell(uv) \in \Sigma$, and likewise $\ell'$ for $G'$; let $\sim$ be a relation between
$\Sigma$ and $\Sigma'$. A path of $G$ is a sequence of vertices $(v_0, \dots, v_n)$ with an edge
from each to the next (vertices may repeat). A path $(v_0, \dots, v_n)$ of $G$ matches a path
$(v'_0, \dots, v'_m)$ of $G'$ when $m = n$, $\ell(v_i) \sim \ell'(v'_i)$ for all $i$, and
$\ell(v_i v_{i+1}) \sim \ell'(v'_i v'_{i+1})$ for all $i < n$. The alignment graph has as vertices
the pairs $(v, v') \in V \times V'$ with $\ell(v) \sim \ell'(v')$ and an edge
$(u, u') \to (v, v')$ when $uv$ and $u'v'$ are edges with matching labels. Then some path of $G$
from $s$ to $t$ matches some path of $G'$ from $s'$ to $t'$ if and only if
$\ell(s) \sim \ell'(s')$ and $(t, t')$ is reachable from $(s, s')$ in the alignment graph. Taking
the existential over $s'$ and $t'$ on both sides gives the same reduction when $s'$ and $t'$ range
over all of $V'$.

Source: Derived here from the repository page
[Pattern-matching rejection of regulatory network models](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/time-series-model-rejection-for-regulatory-networks/pattern-matching-rejection-of-regulatory-network-models.md),
which credits [B. Cummins, T. Gedeon, S. Harker and K. Mischaikow, *Model Rejection and Parameter
Reduction via Time Series* (Theorems 2.5, 2.10 and 3.8 and Propositions 2.12–2.14 and
2.17)][cummins2018model] (not read; unverified). -/
theorem exists_matching_paths_iff_reflTransGen (adj : V → V → Prop) (adj' : V' → V' → Prop)
    (lv : V → Λ) (le : V → V → Λ) (lv' : V' → Λ') (le' : V' → V' → Λ') (rel : Λ → Λ' → Prop)
    (s t : V) (s' t' : V') :
    (∃ (n : ℕ) (p : Fin (n + 1) → V) (p' : Fin (n + 1) → V'),
        p 0 = s ∧ p (Fin.last n) = t ∧ (∀ i : Fin n, adj (p i.castSucc) (p i.succ)) ∧
        p' 0 = s' ∧ p' (Fin.last n) = t' ∧ (∀ i : Fin n, adj' (p' i.castSucc) (p' i.succ)) ∧
        (∀ i, rel (lv (p i)) (lv' (p' i))) ∧
        ∀ i : Fin n, rel (le (p i.castSucc) (p i.succ)) (le' (p' i.castSucc) (p' i.succ))) ↔
      rel (lv s) (lv' s') ∧
        Relation.ReflTransGen (fun x y : V × V' => adj x.1 y.1 ∧ adj' x.2 y.2 ∧
          rel (le x.1 y.1) (le' x.2 y.2) ∧ rel (lv y.1) (lv' y.2)) (s, s') (t, t') := by
  constructor
  · rintro ⟨n, p, p', hp0, hpn, hp, hp'0, hp'n, hp', hlv, hle⟩
    refine ⟨hp0 ▸ hp'0 ▸ hlv 0, ?_⟩
    have key : ∀ k (hk : k ≤ n), Relation.ReflTransGen
        (fun x y : V × V' => adj x.1 y.1 ∧ adj' x.2 y.2 ∧ rel (le x.1 y.1) (le' x.2 y.2) ∧
          rel (lv y.1) (lv' y.2)) (p 0, p' 0) (p ⟨k, by omega⟩, p' ⟨k, by omega⟩) := by
      intro k hk
      induction k with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        exact (ih (by omega)).tail ⟨hp ⟨k, by omega⟩, hp' ⟨k, by omega⟩, hle ⟨k, by omega⟩,
          hlv ⟨k + 1, by omega⟩⟩
    have h2 := key n le_rfl
    rwa [show p ⟨n, by omega⟩ = t from hpn, show p' ⟨n, by omega⟩ = t' from hp'n, hp0, hp'0]
      at h2
  · rintro ⟨hst, hreach⟩
    suffices H : ∀ q : V × V', Relation.ReflTransGen
        (fun x y : V × V' => adj x.1 y.1 ∧ adj' x.2 y.2 ∧ rel (le x.1 y.1) (le' x.2 y.2) ∧
          rel (lv y.1) (lv' y.2)) (s, s') q →
        ∃ (n : ℕ) (p : Fin (n + 1) → V) (p' : Fin (n + 1) → V'),
          p 0 = s ∧ p (Fin.last n) = q.1 ∧ (∀ i : Fin n, adj (p i.castSucc) (p i.succ)) ∧
          p' 0 = s' ∧ p' (Fin.last n) = q.2 ∧ (∀ i : Fin n, adj' (p' i.castSucc) (p' i.succ)) ∧
          (∀ i, rel (lv (p i)) (lv' (p' i))) ∧
          ∀ i : Fin n, rel (le (p i.castSucc) (p i.succ)) (le' (p' i.castSucc) (p' i.succ)) from
      H (t, t') hreach
    intro q hq
    induction hq with
    | refl =>
      exact ⟨0, fun _ => s, fun _ => s', rfl, rfl, fun i => i.elim0, rfl, rfl, fun i => i.elim0,
        fun _ => hst, fun i => i.elim0⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, p, p', hp0, hpn, hp, hp'0, hp'n, hp', hlv, hle⟩ := ih
      refine ⟨n + 1, Fin.snoc p c.1, Fin.snoc p' c.2, ?_, Fin.snoc_last _ _, ?_, ?_,
        Fin.snoc_last _ _, ?_, ?_, ?_⟩
      · rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl, Fin.snoc_castSucc]
        exact hp0
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
          rw [hpn]
          exact hbc.1
        · simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
          exact hp j
      · rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl, Fin.snoc_castSucc]
        exact hp'0
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
          rw [hp'n]
          exact hbc.2.1
        · simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
          exact hp' j
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]
          exact hbc.2.2.2
        · simp only [Fin.snoc_castSucc]
          exact hlv j
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
          rw [hpn, hp'n]
          exact hbc.2.2.1
        · simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
          exact hle j

/-- **Size of the alignment graph.** Let $G$ and $G'$ be finite directed graphs on vertex sets $V$
and $V'$ with edge sets $E$ and $E'$, whose vertices carry labels $\ell(v)$ and $\ell'(v')$ and
whose edges carry labels $\ell(uv)$ and $\ell'(u'v')$, and let $\sim$ be a relation between the
two sets of labels. The alignment graph keeps the pairs $(v, v')$ with $\ell(v) \sim \ell'(v')$,
at most $|V| |V'|$ of them, and has an edge $(u, u') \to (v, v')$ when $uv \in E$, $u'v' \in E'$,
$\ell(uv) \sim \ell'(u'v')$ and $\ell(v) \sim \ell'(v')$, so it has at most $|E| |E'|$ edges.

Source: Derived here from the repository page
[Pattern-matching rejection of regulatory network models](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/time-series-model-rejection-for-regulatory-networks/pattern-matching-rejection-of-regulatory-network-models.md),
which credits [B. Cummins, T. Gedeon, S. Harker and K. Mischaikow, *Model Rejection and Parameter
Reduction via Time Series* (Theorems 2.5, 2.10 and 3.8 and Propositions 2.12–2.14 and
2.17)][cummins2018model] (not read; unverified). -/
theorem card_alignment_le [Fintype V] [Fintype V'] (adj : V → V → Prop) (adj' : V' → V' → Prop)
    (lv : V → Λ) (le : V → V → Λ) (lv' : V' → Λ') (le' : V' → V' → Λ') (rel : Λ → Λ' → Prop)
    [DecidableRel adj] [DecidableRel adj'] [∀ a b, Decidable (rel a b)] :
    (univ.filter fun q : V × V' => rel (lv q.1) (lv' q.2)).card ≤
        Fintype.card V * Fintype.card V' ∧
      (univ.filter fun e : (V × V') × (V × V') => adj e.1.1 e.2.1 ∧ adj' e.1.2 e.2.2 ∧
          rel (le e.1.1 e.2.1) (le' e.1.2 e.2.2) ∧ rel (lv e.2.1) (lv' e.2.2)).card ≤
        (univ.filter fun e : V × V => adj e.1 e.2).card *
          (univ.filter fun e : V' × V' => adj' e.1 e.2).card := by
  refine ⟨(card_filter_le _ _).trans (by rw [card_univ, Fintype.card_prod]), ?_⟩
  rw [← card_product]
  refine card_le_card_of_injOn (fun e => ((e.1.1, e.2.1), (e.1.2, e.2.2))) (fun e he => ?_) ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨he.1, he.2.1⟩
  · intro e₁ _ e₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.1.1 h.2.1) (Prod.ext h.1.2 h.2.2)

end Alignment

section DownSetCount

variable {P : Type*} [PartialOrder P]

/-- The incomparability graph of $P$: distinct elements are adjacent when neither is below the
other. -/
private theorem fromRel_incomparable_adj {x y : P} :
    (SimpleGraph.fromRel fun a b : P => ¬ a ≤ b ∧ ¬ b ≤ a).Adj x y ↔ ¬ x ≤ y ∧ ¬ y ≤ x := by
  simp only [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact ⟨h.2, h.1⟩
  · intro h
    exact ⟨fun hxy => h.1 (hxy ▸ le_rfl), Or.inl h⟩

/-- A chordal incomparability graph excludes an induced $2 + 2$: two relations $u < a$ and
$w < b$ with all other pairs among $u, a, w, b$ incomparable would form an induced $4$-cycle
$u, w, a, b$ of the incomparability graph, whose earliest vertex in a perfect elimination order has
two non-adjacent later neighbours. -/
private theorem not_two_plus_two [Fintype P]
    (hch : (SimpleGraph.fromRel fun a b : P => ¬ a ≤ b ∧ ¬ b ≤ a).IsChordal) {u a w b : P}
    (hua : u < a) (hwb : w < b) (huw : ¬ u ≤ w ∧ ¬ w ≤ u) (hub : ¬ u ≤ b ∧ ¬ b ≤ u)
    (hwa : ¬ w ≤ a ∧ ¬ a ≤ w) (hab : ¬ a ≤ b ∧ ¬ b ≤ a) : False := by
  classical
  set G := SimpleGraph.fromRel fun a b : P => ¬ a ≤ b ∧ ¬ b ≤ a
  rw [SimpleGraph.isChordal_iff_exists_perfectEliminationOrder] at hch
  obtain ⟨m, e, he⟩ := hch
  rw [SimpleGraph.isPerfectEliminationOrder_iff] at he
  have key : ∀ x y z : P, e.symm x < e.symm y → e.symm x < e.symm z → y ≠ z →
      G.Adj x y → G.Adj x z → G.Adj y z := by
    intro x y z hxy hxz hyz hy hz
    have := he hxy hxz (fun h => hyz (e.symm.injective h)) (by simpa using hy) (by simpa using hz)
    simpa using this
  have adj_uw : G.Adj u w := fromRel_incomparable_adj.2 huw
  have adj_wa : G.Adj w a := fromRel_incomparable_adj.2 hwa
  have adj_ab : G.Adj a b := fromRel_incomparable_adj.2 hab
  have adj_bu : G.Adj b u := fromRel_incomparable_adj.2 ⟨hub.2, hub.1⟩
  have nadj_ua : ¬ G.Adj u a := fun h => (fromRel_incomparable_adj.1 h).1 hua.le
  have nadj_wb : ¬ G.Adj w b := fun h => (fromRel_incomparable_adj.1 h).1 hwb.le
  obtain ⟨x, hx, hmin⟩ := ({u, w, a, b} : Finset P).exists_min_image e.symm ⟨u, by simp⟩
  have hlt : ∀ y ∈ ({u, w, a, b} : Finset P), y ≠ x → e.symm x < e.symm y := fun y hy hne =>
    lt_of_le_of_ne (hmin y hy) fun h => hne (e.symm.injective h).symm
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact nadj_wb (key _ _ _ (hlt w (by simp) adj_uw.ne.symm) (hlt b (by simp) adj_bu.ne)
      (fun h => hwb.ne h) adj_uw adj_bu.symm)
  · exact nadj_ua (key _ _ _ (hlt u (by simp) adj_uw.ne) (hlt a (by simp) adj_wa.ne.symm)
      (fun h => hua.ne h) adj_uw.symm adj_wa)
  · exact nadj_wb (key _ _ _ (hlt w (by simp) adj_wa.ne) (hlt b (by simp) adj_ab.ne.symm)
      (fun h => hwb.ne h) adj_wa.symm adj_ab)
  · exact nadj_ua (key _ _ _ (hlt u (by simp) adj_bu.ne.symm) (hlt a (by simp) adj_ab.ne)
      (fun h => hua.ne h) adj_bu adj_ab.symm)

open Classical in
/-- Without an induced $2 + 2$, the sets of strict predecessors within `S` are totally ordered by
inclusion. -/
private theorem filter_lt_subset_total [Fintype P]
    (hch : (SimpleGraph.fromRel fun a b : P => ¬ a ≤ b ∧ ¬ b ≤ a).IsChordal) (S : Finset P)
    (a b : P) : S.filter (· < a) ⊆ S.filter (· < b) ∨ S.filter (· < b) ⊆ S.filter (· < a) := by
  by_contra h
  simp only [not_or, Finset.not_subset] at h
  obtain ⟨⟨u, hu, hub⟩, ⟨w, hw, hwa⟩⟩ := h
  simp only [mem_filter] at hu hub hw hwa
  have hub' : ¬ u < b := fun h => hub ⟨hu.1, h⟩
  have hwa' : ¬ w < a := fun h => hwa ⟨hw.1, h⟩
  have hua := hu.2
  have hwb := hw.2
  refine not_two_plus_two hch hua hwb ⟨fun h => hub' (lt_of_le_of_lt h hwb),
    fun h => hwa' (lt_of_le_of_lt h hua)⟩
    ⟨fun h => ?_, fun h => hwa' ((lt_of_lt_of_le hwb h).trans hua)⟩
    ⟨fun h => ?_, fun h => hub' ((lt_of_lt_of_le hua h).trans hwb)⟩
    ⟨fun h => hub' (lt_of_lt_of_le hua h), fun h => hwa' (lt_of_lt_of_le hwb h)⟩
  · rcases h.lt_or_eq with h | h
    · exact hub' h
    · exact hwa' (lt_of_lt_of_le hwb (h ▸ hua.le))
  · rcases h.lt_or_eq with h | h
    · exact hwa' h
    · exact hub' (lt_of_lt_of_le hua (h ▸ hwb.le))

open Classical in
/-- The counting step: for every finite subset `S`, twice the number of down-sets of `S` is at
most $2 + |S| 2^d$. An element of `S` with the largest set of strict predecessors is maximal and
its incomparable elements form an antichain, so removing it adds at most $2^{d - 1}$ down-sets. -/
private theorem two_mul_card_lowerSubsets_le [Fintype P]
    (hch : (SimpleGraph.fromRel fun a b : P => ¬ a ≤ b ∧ ¬ b ≤ a).IsChordal) (d : ℕ)
    (hd : ∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) → A.card ≤ d) (S : Finset P) :
    2 * (S.powerset.filter fun D => ∀ a ∈ D, ∀ b ∈ S, b ≤ a → b ∈ D).card ≤
      2 + S.card * 2 ^ d := by
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  obtain ⟨x, hxS, hxmax⟩ := S.exists_max_image (fun y => (S.filter (· < y)).card) hS
  have hmaxl : ∀ y ∈ S, ¬ x < y := by
    intro y hy hxy
    have hsub : insert x (S.filter (· < x)) ⊆ S.filter (· < y) := by
      intro z hz
      simp only [mem_insert, mem_filter] at hz ⊢
      rcases hz with rfl | ⟨hzS, hzx⟩
      · exact ⟨hxS, hxy⟩
      · exact ⟨hzS, hzx.trans hxy⟩
    have h1 := card_le_card hsub
    rw [card_insert_of_notMem (by simp)] at h1
    have h2 := hxmax y hy
    omega
  set A := S.filter (fun y => ¬ y ≤ x ∧ ¬ x ≤ y) with hA
  have hxA : x ∉ A := by simp [hA]
  have hanti : IsAntichain (· ≤ ·) ((insert x A : Finset P) : Set P) := by
    intro y hy z hz hyz hle
    simp only [coe_insert, Set.mem_insert_iff, mem_coe, hA, mem_filter] at hy hz
    rcases hy with rfl | ⟨hyS, hyx, hxy⟩ <;> rcases hz with rfl | ⟨hzS, hzx, hxz⟩
    · exact hyz rfl
    · exact hxz hle
    · exact hyx hle
    · have hlt : y < z := lt_of_le_of_ne hle hyz
      have hyz' : y ∈ S.filter (· < z) := mem_filter.2 ⟨hyS, hlt⟩
      rcases filter_lt_subset_total hch S z x with h | h
      · exact hyx (mem_filter.1 (h hyz')).2.le
      · have heq : S.filter (· < x) = S.filter (· < z) :=
          eq_of_subset_of_card_le h (hxmax z hzS)
        have : y ∈ S.filter (· < x) := heq ▸ hyz'
        exact hyx (mem_filter.1 this).2.le
  have hAd : A.card + 1 ≤ d := by
    have := hd _ hanti
    rwa [card_insert_of_notMem hxA] at this
  set L : Finset (Finset P) :=
    S.powerset.filter fun D => ∀ a ∈ D, ∀ b ∈ S, b ≤ a → b ∈ D with hL
  have hsplit := card_filter_add_card_filter_not (s := L) (fun D => x ∉ D)
  have h1 : (L.filter fun D => x ∉ D).card ≤
      ((S.erase x).powerset.filter fun D => ∀ a ∈ D, ∀ b ∈ S.erase x, b ≤ a → b ∈ D).card := by
    refine card_le_card fun D hD => ?_
    simp only [hL, mem_filter, mem_powerset] at hD ⊢
    refine ⟨fun y hy => mem_erase.2 ⟨fun h => hD.2 (h ▸ hy), hD.1.1 hy⟩, fun a ha b hb hba => ?_⟩
    exact hD.1.2 a ha b (mem_of_mem_erase hb) hba
  have h2 : (L.filter fun D => ¬ x ∉ D).card ≤ 2 ^ A.card := by
    rw [← card_powerset]
    refine card_le_card_of_injOn (fun D => D.filter (· ∈ A)) (fun D _ => ?_) ?_
    · rw [mem_coe, mem_powerset]
      exact fun y hy => (mem_filter.1 hy).2
    · intro D1 hD1 D2 hD2 heq
      simp only [hL, coe_filter, mem_filter, mem_powerset, not_not] at hD1 hD2
      have key : ∀ {D D' : Finset P}, (D ⊆ S ∧ ∀ a ∈ D, ∀ b ∈ S, b ≤ a → b ∈ D) ∧ x ∈ D →
          (D' ⊆ S ∧ ∀ a ∈ D', ∀ b ∈ S, b ≤ a → b ∈ D') ∧ x ∈ D' →
          D.filter (· ∈ A) = D'.filter (· ∈ A) → D ⊆ D' := by
        intro D D' hD hD' hDD' y hy
        have hyS := hD.1.1 hy
        by_cases hyx : y ≤ x
        · exact hD'.1.2 x hD'.2 y hyS hyx
        by_cases hxy : x ≤ y
        · rcases hxy.lt_or_eq with h | h
          · exact absurd h (hmaxl y hyS)
          · exact absurd (h ▸ le_rfl) hyx
        · have : y ∈ D.filter (· ∈ A) := mem_filter.2 ⟨hy, by simp [hA, hyS, hyx, hxy]⟩
          rw [hDD'] at this
          exact (mem_filter.1 this).1
      exact Subset.antisymm (key hD1 hD2 heq) (key hD2 hD1 heq.symm)
  have hih := ih (S.erase x) (erase_ssubset hxS)
  have hcard : (S.erase x).card + 1 = S.card := card_erase_add_one hxS
  have hpow : 2 * 2 ^ A.card ≤ 2 ^ d := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) hAd
  rw [← hsplit, ← hcard]
  nlinarith

/-- **Down-sets of a poset with chordal incomparability graph.** Let $P$ be a nonempty finite
partially ordered set whose incomparability graph (distinct elements adjacent when neither is
below the other) is chordal, and suppose every antichain of $P$ has at most $d$ elements. Then
the down-set graph of $P$ has at most $2^d |P|$ vertices: $P$ has at most $2^d |P|$ down-sets. Here
a graph is chordal when it has a perfect elimination order, a listing of its vertices in which the
neighbours of each vertex that come after it are pairwise adjacent. The page states the bound
without assuming $P$ nonempty; it is proved here for nonempty $P$.

Source: Derived here from the repository page
[Pattern-matching rejection of regulatory network models](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/time-series-model-rejection-for-regulatory-networks/pattern-matching-rejection-of-regulatory-network-models.md),
which credits [B. Cummins, T. Gedeon, S. Harker and K. Mischaikow, *Model Rejection and Parameter
Reduction via Time Series* (Theorems 2.5, 2.10 and 3.8 and Propositions 2.12–2.14 and
2.17)][cummins2018model] (not read; unverified). -/
theorem card_lowerSet_le_of_isChordal [Fintype P] [Nonempty P]
    (hch : (SimpleGraph.fromRel fun a b : P => ¬ a ≤ b ∧ ¬ b ≤ a).IsChordal) (d : ℕ)
    (hd : ∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) → A.card ≤ d) :
    Nat.card (LowerSet P) ≤ 2 ^ d * Fintype.card P := by
  classical
  set L : Finset (Finset P) := (univ : Finset P).powerset.filter
    fun D => ∀ a ∈ D, ∀ b ∈ (univ : Finset P), b ≤ a → b ∈ D with hL
  have h := two_mul_card_lowerSubsets_le hch d hd univ
  have hinj : Nat.card (LowerSet P) ≤ L.card := by
    have hmem : ∀ s : LowerSet P, (univ.filter fun x => x ∈ s) ∈ L := fun s => by
      simp only [hL, mem_filter, mem_powerset, subset_univ, mem_univ, true_and, forall_const]
      exact fun a ha b hba => s.lower hba ha
    have := Nat.card_le_card_of_injective (fun s : LowerSet P => (⟨_, hmem s⟩ : L))
      (fun s t hst => by
        have h' := congrArg Subtype.val hst
        ext x
        simpa using congrArg (x ∈ ·) h')
    simpa [Nat.card_eq_fintype_card] using this
  have hd1 : 1 ≤ d := by
    obtain ⟨x⟩ := ‹Nonempty P›
    have := hd {x} (by simp)
    simpa using this
  have hP : 1 ≤ Fintype.card P := Fintype.card_pos
  have h2d : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd1
  rw [card_univ] at h
  nlinarith

end DownSetCount

end Domains.Biology.SystemsBiology.PatternMatchingRejection
