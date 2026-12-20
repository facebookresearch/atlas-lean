/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.ENat.Basic
public import MathlibExt.Combinatorics.Graph.GraphMinor
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi

/-!
# Flip-width from cop budgets

Defined here: adjacency toggles by vertex labels, two inductive winning-position relations,
and their minimum budgets. The cop minimum may be zero; the flip minimum must be positive.
Proved here: isolating a set of at most `k` vertices gives a flip with budget `k + 2 ^ k`.
Applying this move to each cop destination gives the bound on flip-width at the same radius.
-/

namespace SimpleGraph

variable {V : Type*}

/-- **Partition flip.**
Let $G$ and $H$ be simple graphs on the same vertices and let $p$ assign a label to each vertex.
There is a symmetric relation on labels such that, for distinct $x,y$, adjacency in $H$ is the
exclusive-or of adjacency in $G$ and the relation on $p(x),p(y)$.

Sources:
- Defined here.
- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, arXiv:2302.00352 -/
@[expose] public def IsPartitionFlip (G H : SimpleGraph V) {P : Type*} (part : V → P) : Prop :=
  ∃ t : P → P → Prop, Std.Symm t ∧ ∀ x y,
    H.Adj x y ↔ x ≠ y ∧ ¬(G.Adj x y ↔ t (part x) (part y))

/-- **Flip with a label budget.**
A graph $H$ is a $k$-flip of $G$ if there is a map from their common vertex set to
$\{0,\ldots,k-1\}$ for which $H$ is a partition flip of $G$. Labels need not all occur.

Sources:
- Defined here.
- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, arXiv:2302.00352 -/
@[expose] public def IsKFlip (G H : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ part : V → Fin k, G.IsPartitionFlip H part

private lemma of_partition {G H : SimpleGraph V} {P : Type*} [Fintype P] (part : V → P)
    (h : G.IsPartitionFlip H part) {k : ℕ} (hk : Fintype.card P ≤ k) : G.IsKFlip H k := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card P ≤ Fintype.card (Fin k) by simpa using hk)
  obtain ⟨t, hsym, hf⟩ := h
  let t' (i j : Fin k) := ∃ a b, e a = i ∧ e b = j ∧ t a b
  refine ⟨e ∘ part, t', ⟨fun i j ⟨a, b, ha, hb, ht⟩ => ⟨b, a, hb, ha, hsym.symm _ _ ht⟩⟩, ?_⟩
  have h' (a b) : t' (e a) (e b) ↔ t a b := by simp [t', e.injective.eq_iff]
  intro x y; simpa only [Function.comp_apply, h'] using hf x y

-- Defined here: a spanning graph in which all vertices of S are isolated.
private abbrev isolated (G : SimpleGraph V) (S : Finset V) :=
  ((⊤ : G.Subgraph).induce (↑S : Set V)ᶜ).spanningCoe

private lemma isolated_adj (G : SimpleGraph V) (S : Finset V) (u v : V) :
    (isolated G S).Adj u v ↔ u ∉ S ∧ v ∉ S ∧ G.Adj u v := Iff.rfl

private lemma isolate_finset (G : SimpleGraph V) (S : Finset V) {k : ℕ} (hk : S.card ≤ k) :
    G.IsKFlip (isolated G S) (k + 2 ^ k) := by
  classical
  let part (v : V) : S ⊕ (S → Bool) := if h : v ∈ S then Sum.inl ⟨v, h⟩
    else Sum.inr fun a => decide (G.Adj a.val v)
  let toggle : S ⊕ (S → Bool) → S ⊕ (S → Bool) → Prop
    | .inl a, .inl b => G.Adj a.val b.val
    | .inl a, .inr f | .inr f, .inl a => f a = true
    | .inr _, .inr _ => False
  apply of_partition part _ (by
    simpa [Fintype.card_sum, Fintype.card_fun] using
      Nat.add_le_add hk (Nat.pow_le_pow_right (by decide : 0 < 2) hk))
  refine ⟨toggle, ⟨fun a b => ?_⟩, ?_⟩
  · cases a <;> cases b <;> simp [toggle, G.adj_comm]
  · intro x y; rw [isolated_adj]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp [hx, hy, part, toggle]
    · simp [hx, hy, part, toggle]
    · simp [hx, hy, part, toggle, G.adj_comm y x]
    · simpa [hx, hy, part, toggle] using (fun h : G.Adj x y => h.ne)

/-- **Isolating a vertex set.**
In a finite simple graph, let $S$ have at most $k$ vertices. Keeping exactly the edges with both
endpoints outside $S$, on the original vertex set, gives a $(k+2^k)$-flip.

Sources:
- Proved here.
- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, arXiv:2302.00352 -/
public theorem isKFlip_isolate [Finite V] (G : SimpleGraph V) (S : Set V) {k : ℕ}
    (hk : S.ncard ≤ k) : G.IsKFlip ((⊤ : G.Subgraph).induce Sᶜ).spanningCoe (k + 2 ^ k) := by
  classical
  let := Fintype.ofFinite V
  have hk' : S.toFinset.card ≤ k := by rwa [← Set.ncard_coe_finset, Set.coe_toFinset]
  simpa only [isolated, Set.coe_toFinset] using isolate_finset G S.toFinset hk'

/-- **Winning cop positions.**
For a radius $r\in\mathbb N\cup\{\infty\}$ and budget $k$, a position consists of an
old finite set $A$ and a vertex $v$. The winning positions form the least relation with the
following rule. Choose a destination set $B$ of at most $k$ vertices. For every path in $G$ from
$v$ of length at most $r$ that avoids $A\cap B$, each endpoint $w$ outside $B$ must give a winning
position $(B,w)$. Such a choice makes $(A,v)$ winning.

Sources:
- Defined here.
- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, arXiv:2302.00352 -/
public inductive CopWinning (G : SimpleGraph V) (r : ℕ∞) (k : ℕ) : Finset V → V → Prop where
  | move {old : Finset V} {v : V} (dest : Finset V) (budget : dest.card ≤ k)
      (answer : ∀ w, (∃ p : G.Walk v w, p.IsPath ∧ (p.length : ℕ∞) ≤ r ∧
        ∀ u ∈ p.support, u ∉ old ∨ u ∉ dest) → w ∉ dest → CopWinning G r k dest w) :
      CopWinning G r k old v

/-- **Winning flip positions.**
For a base graph $G$, radius $r\in\mathbb N\cup\{\infty\}$ and budget $k$, a position consists
of a current graph $H$ and a vertex $v$. The winning positions form the least relation with the
following rule. Choose a $k$-flip $K$ of $G$. Each endpoint $w$ of a path from $v$ of length at
most $r$ in $H$ that has a neighbor in $K$ must give a winning position $(K,w)$. Such a choice
makes $(H,v)$ winning.

Sources:
- Defined here.
- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, arXiv:2302.00352 -/
public inductive FlipWinning (G : SimpleGraph V) (r : ℕ∞) (k : ℕ) : SimpleGraph V → V → Prop where
  | move {old : SimpleGraph V} {v : V} (next : SimpleGraph V) (legal : G.IsKFlip next k)
      (answer : ∀ w, (∃ p : old.Walk v w, p.IsPath ∧ (p.length : ℕ∞) ≤ r) →
        (∃ z, next.Adj w z) → FlipWinning G r k next w) : FlipWinning G r k old v

private lemma lift_isolated_walk (G : SimpleGraph V) (S : Finset V) {v w : V}
    (p : (isolated G S).Walk v w) (hv : v ∉ S) :
    ∃ q : G.Walk v w, q.length = p.length ∧ q.support = p.support ∧ ∀ z ∈ q.support, z ∉ S := by
  induction p with
  | nil => exact ⟨.nil, rfl, rfl, by simpa using hv⟩
  | cons h p ih =>
    obtain ⟨_, hv', he⟩ := (isolated_adj ..).mp h
    obtain ⟨q, hlen, hsupp, hq⟩ := ih hv'
    exact ⟨.cons he q, by simp [hlen], by simp [hsupp], by simpa [hv] using hq⟩

private lemma simulate {G : SimpleGraph V} {r : ℕ∞} {k : ℕ} {S : Finset V} {v : V}
    (h : G.CopWinning r k S v) (hv : v ∉ S) : G.FlipWinning r (k + 2 ^ k) (isolated G S) v := by
  induction h with
  | move dest budget answer ih =>
    refine .move (isolated G dest) (isolate_finset G dest budget) ?_
    intro w ⟨p, hpath, hp⟩ ⟨z, hz⟩
    have hw := ((isolated_adj ..).mp hz).1
    obtain ⟨q, hlen, hsupp, hq⟩ := lift_isolated_walk G _ p hv
    have hpath' : q.IsPath := Walk.IsPath.mk' (hsupp ▸ hpath.support_nodup)
    exact ih w ⟨q, hpath', hlen ▸ hp, fun u hu => Or.inl (hq u hu)⟩ hw hw

private lemma simulate_start {G : SimpleGraph V} {r : ℕ∞} {k : ℕ}
    (h : ∀ v, G.CopWinning r k ∅ v) : ∀ v, G.FlipWinning r (k + 2 ^ k) G v := by
  have h0 : isolated G ∅ = G := by ext x y; simp
  intro v
  simpa only [h0] using simulate (h v) (Finset.notMem_empty v)

private lemma cops_can_win [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    ∃ k : ℕ, ∀ v, G.CopWinning r k ∅ v := by
  classical
  let := Fintype.ofFinite V
  refine ⟨Fintype.card V, fun _ => .move Finset.univ (by simp) ?_⟩
  exact fun w _ hn => (hn (Finset.mem_univ w)).elim

private lemma flips_can_win [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ v, G.FlipWinning r k G v := by
  obtain ⟨k, h⟩ := cops_can_win G r
  exact ⟨k + 2 ^ k, by have := Nat.two_pow_pos k; omega, simulate_start h⟩

/-- **Cop-width at a radius.**
For a finite simple graph and radius $r\in\mathbb N\cup\{\infty\}$, this is the least natural
budget for which every starting vertex gives a winning cop position with empty old set.

Sources:
- Defined here.
- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, arXiv:2302.00352 -/
public noncomputable def copWidth [Finite V] (G : SimpleGraph V) (r : ℕ∞) : ℕ :=
  by classical exact Nat.find (cops_can_win G r)

/-- **Flip-width at a radius.**
For a finite simple graph $G$ and radius $r\in\mathbb N\cup\{\infty\}$, this is the least
positive budget for which every starting vertex gives a winning flip position with current graph
$G$ and base graph $G$.

Sources:
- Defined here.
- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, arXiv:2302.00352 -/
public noncomputable def flipWidth [Finite V] (G : SimpleGraph V) (r : ℕ∞) : ℕ :=
  by classical exact Nat.find (flips_can_win G r)

/-- **Least winning cop budget.**
For a finite simple graph at radius $r\in\mathbb N\cup\{\infty\}$, its cop-width is itself a
winning budget from the empty old set at every vertex. It is no greater than any such budget.

Sources:
- Proved here.
- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, arXiv:2302.00352 -/
public theorem copWidth_isLeast [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    IsLeast {k : ℕ | ∀ v, G.CopWinning r k ∅ v} (G.copWidth r) := by
  classical exact ⟨Nat.find_spec (cops_can_win G r), fun _ => Nat.find_min' (cops_can_win G r)⟩

/-- **Least positive winning flip budget.**
For a finite simple graph $G$ at radius $r\in\mathbb N\cup\{\infty\}$, its flip-width is
positive and wins from current graph $G$ at every vertex. It is no greater than any positive
budget with that property.

Sources:
- Proved here.
- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, arXiv:2302.00352 -/
public theorem flipWidth_isLeast [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    IsLeast {k : ℕ | 1 ≤ k ∧ ∀ v, G.FlipWinning r k G v} (G.flipWidth r) := by
  classical exact ⟨Nat.find_spec (flips_can_win G r), fun _ => Nat.find_min' (flips_can_win G r)⟩

attribute [local instance] MetaMathlibExt.FinGraph.fin

/-- **Bounded flip-width of a class.**
For each finite natural radius $r$, a single natural bound $k$ must satisfy
$\operatorname{flipWidth}(G,r)\le k$ for every finite graph $G$ in the class. The bound may
depend on $r$.

Sources:
- Defined here.
- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, arXiv:2302.00352 -/
@[expose] public def _root_.MetaMathlibExt.FinGraph.BoundedFlipWidth
    (C : Set MetaMathlibExt.FinGraph) : Prop :=
  ∀ r : ℕ, ∃ k : ℕ, ∀ G ∈ C, G.G.flipWidth r ≤ k

/-- **Flip-width from a winning cop budget.**
For a finite simple graph at radius $r\in\mathbb N\cup\{\infty\}$, if budget $k$ wins from the
empty cop set at every vertex, its flip-width is at most $k+2^k$. In particular, with $c$ its
cop-width at $r$, its flip-width at $r$ is at most $c+2^c$.

Sources:
- Proved here.
- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, arXiv:2302.00352 -/
public theorem flipWidth_le_copWidth_add_pow [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    (∀ k : ℕ, (∀ v, G.CopWinning r k ∅ v) → G.flipWidth r ≤ k + 2 ^ k) ∧
      G.flipWidth r ≤ G.copWidth r + 2 ^ G.copWidth r := by
  classical
  have hk (k : ℕ) (h : ∀ v, G.CopWinning r k ∅ v) : G.flipWidth r ≤ k + 2 ^ k :=
    (G.flipWidth_isLeast r).2 ⟨by have := Nat.two_pow_pos k; omega, simulate_start h⟩
  exact ⟨hk, hk _ (G.copWidth_isLeast r).1⟩

end SimpleGraph
