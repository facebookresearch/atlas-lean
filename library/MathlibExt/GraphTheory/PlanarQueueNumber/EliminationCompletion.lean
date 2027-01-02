/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.TreeDecomposition
public import MathlibExt.GraphTheory.PlanarQueueNumber.FiniteRank
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Fintype.EquivFin

/-! # Completing the bags of a tree decomposition to cliques -/

namespace PlanarQueueNumber

open SimpleGraph Set

/-- **Bounded elimination order.** An injective perfect elimination ranking in which at most $k$
neighbors of each vertex remain when it is eliminated. -/
public structure BoundedElimination {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  /-- **Elimination rank.** Smaller ranks are eliminated first. -/
  rank : V → ℕ
  /-- **Distinct ranks.** Ranks distinguish all vertices. -/
  injective : Function.Injective rank
  /-- **Later-neighbor clique.** Distinct later neighbors of a vertex are adjacent. -/
  clique : ∀ {x y z}, G.Adj x y → G.Adj x z → rank x < rank y → rank x < rank z → y ≠ z → G.Adj y z
  /-- **Width bound.** At most $k$ later neighbors occur at any vertex. -/
  bound : ∀ x (S : Finset V), (∀ y ∈ S, G.Adj x y ∧ rank x < rank y) → S.card ≤ k

private theorem nearest_on_path {V : Type*} {G : SimpleGraph V} (D : G.TreeDecomposition)
    {a : V} {r t b : D.ι} (ht : a ∈ D.bag t) (hb : a ∈ D.bag b)
    (hmin : ∀ s, a ∈ D.bag s → D.T.dist r b ≤ D.T.dist r s) (q : D.T.Walk r t) (hq : q.IsPath) :
    b ∈ q.support := by
  obtain ⟨w, hw, hbmem⟩ := D.exists_isPath_mem_support a ht hb hmin
  exact (D.isTree.existsUnique_path r t).unique hq hw ▸ hbmem

private theorem suffix_mem {I : Type*} [DecidableEq I] {H : SimpleGraph I} {r t a b : I}
    (q : H.Walk r t)
    (hshort : q.length = H.dist r t) (ha : a ∈ q.support) (hb : b ∈ q.support)
    (horder : H.dist r a ≤ H.dist r b) : b ∈ (q.dropUntil a ha).support := by
  classical
  rcases (Walk.mem_support_append_iff (q.takeUntil a ha) (q.dropUntil a ha)).mp
    (show b ∈ ((q.takeUntil a ha).append (q.dropUntil a ha)).support by rwa [q.take_spec]) with h
      | h
  · by_cases e : b = a
    · subst b; exact Walk.start_mem_support _
    let pre := q.takeUntil a ha
    have sp := congrArg Walk.length (pre.take_spec h)
    rw [Walk.length_append] at sp
    have positive := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (p := pre.dropUntil b h) e)
    have lower := SimpleGraph.dist_le (pre.takeUntil b h)
    have minpre : pre.length = H.dist r a := length_eq_dist_of_subwalk hshort (q.isSubwalk_takeUntil
      ha)
    omega
  · exact h

/-- **Completion by cliques.** Every finite graph with a tree decomposition of width at most $k$
is contained, on the same vertices, in a graph with a perfect elimination ranking of width at most
$k$. -/
public theorem bounded_elimination_completion {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hw : G.HasTreewidthAtMost k) : ∃ H : SimpleGraph V, G ≤ H ∧ Nonempty (BoundedElimination H
      k) := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  obtain ⟨D,hD⟩ := hw
  obtain ⟨r⟩ := D.isTree.connected.nonempty
  let top (v : V) := Function.argminOn (D.T.dist r) {t | v ∈ D.bag t} (D.cover v)
  have mem (v : V) : v ∈ D.bag (top v) := Function.argminOn_mem (f := D.T.dist r) {t | v ∈ D.bag t}
    (D.cover v)
  have near (v : V) (t : D.ι) (ht : v ∈ D.bag t) : D.T.dist r (top v) ≤ D.T.dist r t :=
    Function.argminOn_le (f := D.T.dist r) {s | v ∈ D.bag s} ht
  let H : SimpleGraph V := {
    Adj x y := x ≠ y ∧ ∃ t, x ∈ D.bag t ∧ y ∈ D.bag t
    symm := ⟨fun _ _ ⟨hne,t,hx,hy⟩ => ⟨hne.symm,t,hy,hx⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  let key (v : V) : ℕᵒᵈ ×ₗ Fin (Fintype.card V) := toLex (OrderDual.toDual (D.T.dist r (top v)),
    Fintype.equivFin V v)
  have inj : Function.Injective key := fun _ _ h => (Fintype.equivFin V).injective (congrArg
    (fun s => (ofLex s).2) h)
  have lat {x y : V} (hxy : H.Adj x y) (hord : rankBy key x < rankBy key y) : y ∈ D.bag (top x) :=
    by
    obtain ⟨_,t,hx,hy⟩ := hxy
    obtain ⟨q,hq⟩ := D.isTree.connected.exists_walk_length_eq_dist r t
    have path := q.isPath_of_length_eq_dist hq
    have px := nearest_on_path D hx (mem x) (near x) q path
    have py := nearest_on_path D hy (mem y) (near y) q path
    have dep : D.T.dist r (top y) ≤ D.T.dist r (top x) := by
      rcases Prod.Lex.lt_iff.mp (rankBy_lt_iff.mp hord) with h | h
      · exact (show D.T.dist r (top y) < D.T.dist r (top x) from h).le
      · exact le_of_eq (show D.T.dist r (top x) = D.T.dist r (top y) from h.1).symm
    exact D.coherent (top y) t (top x) (q.dropUntil (top y) py) (path.dropUntil py)
      (suffix_mem q hq py px dep) ⟨mem y,hy⟩
  refine ⟨H,fun x y h => ⟨h.ne,D.edge_mem x y h⟩,⟨⟨rankBy key,rankBy_injective inj,?_,?_⟩⟩⟩
  · intro x y z hxy hxz hy hz hyz
    exact ⟨hyz,top x,lat hxy hy,lat hxz hz⟩
  · intro x S hS
    have fresh : x ∉ S := fun hx => (hS x hx).1.ne rfl
    have incl : (↑(insert x S) : Set V) ⊆ D.bag (top x) := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact mem _
      · exact lat (hS y hy).1 (hS y hy).2
    have hsz := (Set.encard_mono incl).trans (hD (top x))
    rw [Set.encard_coe_eq_coe_finsetCard,Finset.card_insert_of_notMem fresh] at hsz
    have hn : S.card + 1 ≤ k + 1 := by exact_mod_cast hsz
    omega

end PlanarQueueNumber
