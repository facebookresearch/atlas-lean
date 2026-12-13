/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TreeCardinalityCut.Table
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
import MathlibExt.Combinatorics.SimpleGraph.EdgeBoundary

/-!
# The edge-isoperimetric profile of a weighted tree

Build a rooted decomposition from the original finite graph, run a single shared cut table, and
read off both costs and vertex sets for every side size. When addition preserves order, the even
midpoint gives an exact minimum-weight bisection. On a nontree the solver declines instead of
silently optimizing a spanning tree and ignoring its missing edges.
-/

public section

namespace Cslib.Algorithms.Lean.TreeCardinalityCut

open Finset SimpleGraph

variable {V W : Type*} [DecidableEq V] {n : ℕ}

private def attachLeaf (a : Piece V) (x y : V) : Piece V :=
  match a with
  | .atom v => (Piece.atom v).join (.atom y)
  | .join l r => if x ∈ l.vertices then (attachLeaf l x y).join r else l.join (attachLeaf r x y)

private theorem attach_spec (a : Piece V) (ha : a.Valid) {x y : V} (old : x ∈ a.vertices)
    (fresh : y ∉ a.vertices) :
    let b := attachLeaf a x y
    b.Valid ∧ b.root = a.root ∧ b.vertices = insert y a.vertices ∧
      b.edges = insert s(x, y) a.edges := by
  induction a with
  | atom v =>
    have e : x = v := mem_singleton.mp old
    subst x
    have ne : y ≠ v := fun e => fresh (e ▸ (mem_singleton_self v))
    simpa [attachLeaf,Piece.Valid,Piece.vertices,Piece.root,Piece.edges,Ne.symm ne] using
      (Finset.pair_comm v y)
  | join l r il ir =>
    have nl : y ∉ l.vertices := fun m => fresh (mem_union_left _ m)
    have nr : y ∉ r.vertices := fun m => fresh (mem_union_right _ m)
    by_cases side : x ∈ l.vertices
    · obtain ⟨v,root,vs,es⟩ := il ha.1 side nl
      have disj : Disjoint (insert y l.vertices) r.vertices := by
        exact disjoint_insert_left.mpr ⟨nr,ha.2.2⟩
      simp [attachLeaf,side,Piece.Valid,Piece.vertices,Piece.root,Piece.edges,v,root,vs,es,
        ha.2.1,disj,insert_comm]
    · have m : x ∈ r.vertices := (mem_union.mp old).resolve_left side
      obtain ⟨v,root,vs,es⟩ := ir ha.2.1 m nr
      have disj : Disjoint l.vertices (insert y r.vertices) :=
        disjoint_insert_right.mpr ⟨nl,ha.2.2⟩
      simp [attachLeaf,side,Piece.Valid,Piece.vertices,Piece.root,Piece.edges,v,root,vs,es,
        ha.1,disj,insert_comm]

private def nextEdge (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :=
  ((List.finRange n).product (List.finRange n)).find? fun q =>
    decide (q.1 ∈ S ∧ q.2 ∉ S ∧ G.Adj q.1 q.2)

private theorem next_ok {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {S : Finset (Fin n)} {q}
    (h : nextEdge G S = some q) : q.1 ∈ S ∧ q.2 ∉ S ∧ G.Adj q.1 q.2 := by
  unfold nextEdge at h; have yes := List.find?_some h; exact of_decide_eq_true yes

private theorem no_next {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hg : G.Connected)
    {S : Finset (Fin n)} (ne : S.Nonempty) (no : nextEdge G S = none) : S = univ := by
  apply eq_univ_of_forall; intro y; by_contra hy; obtain ⟨v,hv⟩ := ne
  obtain ⟨x,hx,z,hz,adj⟩ := hg.preconnected.exists_adj_of_mem_of_notMem
    (s := (S : Set (Fin n))) hv hy
  have h := List.find?_eq_none.mp no (x,z) (by simp)
  change x ∈ S at hx; change z ∉ S at hz; simp [hx,hz,adj] at h

private def grow (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ → Piece (Fin n) → Piece (Fin n)
  | 0,a => a
  | k+1,a => match nextEdge G a.vertices with
    | none => a
    | some q => grow G k (attachLeaf a q.1 q.2)

private def Safe (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n) (a : Piece (Fin n)) :=
  a.Valid ∧ a.edges ⊆ G.edgeFinset ∧ (∀ x ∈ a.vertices, G.Reachable r x) ∧
    a.edges.card + 1 = a.vertices.card

private theorem grow_safe (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n) (k : ℕ)
    (a : Piece (Fin n)) (ok : Safe G r a) : Safe G r (grow G k a) := by
  induction k generalizing a with
  | zero => exact ok
  | succ k ih =>
    rw [grow]; split
    · exact ok
    next q h =>
      obtain ⟨old,fresh,adj⟩ := next_ok h
      obtain ⟨v,_,vs,es⟩ := attach_spec a ok.1 old fresh
      have absent : s(q.1, q.2) ∉ a.edges := fun m => fresh (a.endpoint_mem m (by simp))
      apply ih; refine ⟨v,?_,?_,?_⟩
      · rw [es]; exact insert_subset (mem_edgeFinset.mpr adj) ok.2.1
      · rw [vs]; intro x hx; rcases mem_insert.mp hx with rfl | mem
        · exact (ok.2.2.1 _ old).trans adj.reachable
        · exact ok.2.2.1 _ mem
      · rw [vs,es,card_insert_of_notMem absent,card_insert_of_notMem fresh,← ok.2.2.2]

private theorem grow_full (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hg : G.Connected)
    (k : ℕ) (a : Piece (Fin n)) (v : a.Valid) (room : n - a.vertices.card ≤ k) :
    (grow G k a).vertices = univ := by
  induction k generalizing a with
  | zero =>
    change a.vertices = univ; apply eq_univ_of_card; simp only [Fintype.card_fin]
    have := card_le_univ a.vertices
    simp only [Fintype.card_fin] at this; omega
  | succ k ih =>
    rw [grow]; split
    next no => exact no_next hg ⟨_,a.root_mem⟩ no
    next q h =>
      obtain ⟨old,fresh,_⟩ := next_ok h
      obtain ⟨valid,_,vs,_⟩ := attach_spec a v old fresh
      apply ih _ valid; rw [vs,card_insert_of_notMem fresh]; omega

/-- **Recognize a tree and build its cut decomposition.** Add one fresh vertex along an
original edge at each step. Accept only if all input vertices and exactly the input edges
have been recovered, so a missing edge in a cyclic graph cannot change the objective.

Source: the decomposition-based method of Hanaka et al.,
[§3.1, p. 4](https://arxiv.org/pdf/2002.12706v2#page=4); this tree recognition pass is given here. -/
def decompose? (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n) :
    Option (Piece (Fin n)) :=
  let a := grow G n (.atom r)
  if a.vertices = univ ∧ a.edges = G.edgeFinset then some a else none

/-- **The decomposition recovers precisely the input tree.** Acceptance yields disjoint
pieces spanning all vertices and exactly the original edge set; rejection means the graph
is not a tree.

Source: the tree specialization of the cut states in Hanaka et al.,
[§3.1](https://arxiv.org/pdf/2002.12706v2#page=4). Exact reconstruction is proved here. -/
theorem decompose?_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n) :
    match decompose? G r with
    | none => ¬ G.IsTree
    | some a => G.IsTree ∧ a.Valid ∧ a.vertices = univ ∧ a.edges = G.edgeFinset := by
  let a := grow G n (.atom r)
  have start : Safe G r (.atom r) := by
    simp [Safe,Piece.Valid,Piece.edges,Piece.vertices]
  have ok : Safe G r a := grow_safe G r n _ start
  by_cases matchTree : a.vertices = univ ∧ a.edges = G.edgeFinset
  · rw [decompose?,ite_eq_left matchTree]; refine ⟨?_,ok.1,matchTree⟩
    have reach := (G.connected_iff_exists_forall_reachable).mpr
      ⟨r,fun x => ok.2.2.1 x (matchTree.1 ▸ mem_univ _)⟩
    apply isTree_iff_connected_and_card.mpr; refine ⟨reach,?_⟩
    rw [Nat.card_eq_fintype_card,← edgeFinset_card,← matchTree.2,ok.2.2.2,matchTree.1,card_univ,
      Nat.card_eq_fintype_card]
  · rw [decompose?,ite_eq_right matchTree]; intro tree; apply matchTree
    have full : a.vertices = univ := grow_full G tree.connected n (.atom r) trivial (by omega)
    have sz := ok.2.2.2; rw [full,card_univ,Fintype.card_fin] at sz
    have cnt := tree.card_edgeFinset
    exact ⟨full,eq_of_subset_of_card_le ok.2.1 (by simp only [Fintype.card_fin] at cnt; omega)⟩

/-- **All cardinalities from one cut table.** Build one table and select an entry at each
size from zero through the number of vertices. On a valid piece, if adding a fixed weight
preserves order, entry $k$ attains the minimum boundary weight of a $k$-element subset.
Only the final choice forgets which side contains the root.

Source: Hanaka et al., [§3.1](https://arxiv.org/pdf/2002.12706v2#page=4), for computing all
cardinality states of a bag; this tree specialization returns a witness at each size. -/
def profile [AddCommMonoid W] [LinearOrder W] (w : Sym2 V → W) (a : Piece V) :
    List (W × Finset V) :=
  let row := table w a
  (List.range (a.vertices.card + 1)).map fun k => (select row k).getD (0,∅)

/-- **Every in-range entry of a valid assembly is attained and, when addition preserves order,
globally minimal.** In particular the default used for an absent entry is never needed for a valid
tree piece.

Source: Hanaka et al., [§3.1](https://arxiv.org/pdf/2002.12706v2#page=4), for the cut value
at each fixed size and interface. Witness attainment is proved here. -/
theorem profile_spec [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
    (w : Sym2 V → W) (a : Piece V) (ha : a.Valid) :
    (profile w a).length = a.vertices.card + 1 ∧ ∀ k (h : k < (profile w a).length),
      let z := (profile w a)[k]
      z.2 ⊆ a.vertices ∧ z.2.card = k ∧ boundary w a.edges z.2 = z.1 ∧
        ∀ R ⊆ a.vertices, R.card = k → z.1 ≤ boundary w a.edges R := by
  refine ⟨by simp [profile],?_⟩; intro k hk
  have small : k < a.vertices.card + 1 := by simpa [profile] using hk
  simp only [profile,List.getElem_map,List.getElem_range]
  have spec := select_spec w a ha k
  cases eq : select (table w a) k with
  | none => rw [eq] at spec; omega
  | some z => obtain ⟨c,S⟩ := z; rw [eq] at spec; exact spec

/-- **Weighted tree boundary profile from an ordinary graph.** Given a starting vertex,
recognize and decompose the graph. A nontree is rejected. On a tree, when adding a fixed
weight preserves order, the result gives one cheapest cut for each side size. Signed integer
or real weights satisfy this condition. The starting vertex may affect which tied witness wins.

Source: Hanaka et al., [§3–3.1, pp. 3–4](https://arxiv.org/pdf/2002.12706v2#page=3), for
weighted bisection via cardinality states; this program computes minima on trees. -/
def graphProfile (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [AddCommMonoid W] [LinearOrder W]
    (w : Sym2 (Fin n) → W) (r : Fin n) : Option (List (W × Finset (Fin n))) :=
  (decompose? G r).map (profile w)

/-- **Exact edge-isoperimetric profile on the original edges.** If the input is a tree and
addition preserves order, the output contains $n+1$ entries; entry $k$ pays exactly the weight of
the original edges crossing its $k$-element vertex set, no more than for any other such set. If
the input is not a tree, the solver rejects it rather than reporting an optimum on one of its
spanning trees.

Source: Hanaka et al., [§3.1](https://arxiv.org/pdf/2002.12706v2#page=4), for optimizing a
cardinality state. The minimum, original-edge and full-profile statements are proved here. -/
theorem graphProfile_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W] (w : Sym2 (Fin n) → W) (r : Fin n) :
    match graphProfile G w r with
    | none => ¬ G.IsTree
    | some row => G.IsTree ∧ row.length = n + 1 ∧ ∀ k (h : k < row.length),
        let z := row[k]
        z.2.card = k ∧ boundary w G.edgeFinset z.2 = z.1 ∧
          ∀ R : Finset (Fin n), R.card = k → z.1 ≤ boundary w G.edgeFinset R := by
  have ok := decompose?_spec G r; unfold graphProfile; cases eq : decompose? G r with
  | none => rw [eq] at ok; exact ok
  | some a =>
    rw [eq] at ok; obtain ⟨tree,valid,vs,es⟩ := ok
    obtain ⟨len,all⟩ := profile_spec w a valid
    refine ⟨tree,by simpa [vs] using len,?_⟩; intro k h
    obtain ⟨_,size,cost,least⟩ := all k h
    exact ⟨size,es ▸ cost,fun R sr => es ▸ least R (vs ▸ subset_univ _) sr⟩

/-- **Complementing the chosen side preserves the boundary.** Every edge crosses a set
exactly when it crosses its complement; signed and zero weights pose no exception.

Source: the undirected bipartition objective in Hanaka et al.,
[§3, p. 3](https://arxiv.org/pdf/2002.12706v2#page=3). -/
theorem boundary_compl [Fintype V] [AddCommMonoid W] (w : Sym2 V → W) (E : Finset (Sym2 V))
    (S : Finset V) : boundary w E Sᶜ = boundary w E S := by
  unfold boundary; apply sum_congr rfl; intro e _; induction e using Sym2.ind with | _ x y =>
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [crosses,hx,hy]

/-- **The optimal profile is symmetric in side size.** Complementing any minimum of
size $k$ produces a minimum of size $n - k$ with the same value. The returned witnesses
may differ from these complements when there are ties.

Source: deduced here from the undirected objective in Hanaka et al.,
[§3, p. 3](https://arxiv.org/pdf/2002.12706v2#page=3). -/
theorem profile_symmetric (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W] (w : Sym2 (Fin n) → W) (r : Fin n)
    {row} (found : graphProfile G w r = some row) (k : ℕ) (hk : k < row.length)
    (hk' : n - k < row.length) : row[k].1 = row[n - k].1 := by
  have h := graphProfile_spec G w r; rw [found] at h
  obtain ⟨size,cost,least⟩ := h.2.2 k hk
  obtain ⟨size',cost',least'⟩ := h.2.2 (n - k) hk'
  have bound : k ≤ n := by have len := h.2.1; omega
  have a := least (row[n - k].2)ᶜ (by rw [card_compl,size',Fintype.card_fin]; omega)
  have b := least' (row[k].2)ᶜ (by rw [card_compl,size,Fintype.card_fin])
  rw [boundary_compl,cost'] at a; rw [boundary_compl,cost] at b; exact le_antisymm a b

/-- **Read the minimum cut of a specified side size.** When addition preserves
order, return the minimum weight and
a vertex witness, or no result if the graph is not a tree or the size exceeds its order.
The two sides are not required to induce connected subgraphs.

Source: Hanaka et al., [§3.1, p. 4](https://arxiv.org/pdf/2002.12706v2#page=4), for cuts
at a specified size. -/
def cutAt (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [AddCommMonoid W] [LinearOrder W]
    (w : Sym2 (Fin n) → W) (r : Fin n) (k : ℕ) : Option (W × Finset (Fin n)) :=
  (graphProfile G w r).bind fun row => row[k]?

/-- **Sharp weighted cut for a prescribed number of vertices.** On a tree every size
from zero through its order is feasible. When addition preserves order, the returned set
attains the least boundary weight amongst all sets of exactly that size.

Source: the fixed-cardinality states in Hanaka et al.,
[§3.1](https://arxiv.org/pdf/2002.12706v2#page=4); the witness and minimum are proved here. -/
theorem cutAt_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W] (w : Sym2 (Fin n) → W)
    (r : Fin n) (k : ℕ) :
    match cutAt G w r k with
    | none => ¬G.IsTree ∨ n < k
    | some (c,S) => G.IsTree ∧ S.card = k ∧ boundary w G.edgeFinset S = c ∧
        IsLeast {b | ∃ R : Finset (Fin n), R.card = k ∧ boundary w G.edgeFinset R = b} c := by
  have h := graphProfile_spec G w r; unfold cutAt; cases p : graphProfile G w r with
  | none => rw [p] at h; exact Or.inl h
  | some row =>
    rw [p] at h; obtain ⟨tree,len,all⟩ := h
    simp only [Option.bind_some]; by_cases small : k < row.length
    · rw [List.getElem?_eq_getElem small]; obtain ⟨size,cost,least⟩ := all k small
      refine ⟨tree,size,cost,⟨_,size,cost⟩,?_⟩; rintro _ ⟨R,s,rfl⟩; exact least R s
    · rw [List.getElem?_eq_none (by omega : row.length ≤ k)]; exact Or.inr (by omega)

/-- **An exact weighted tree bisection.** Prescribe the smaller half of the vertices;
for even order both sides then have equal size. The program returns one side and the
weight of all crossing edges, rather than partitioning the tree's edges into two trees.

Source: Hanaka et al., [§3, p. 3](https://arxiv.org/pdf/2002.12706v2#page=3), for balanced
vertex bipartitions with weighted crossing edges. -/
def bisect (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [AddCommMonoid W] [LinearOrder W]
    (w : Sym2 (Fin n) → W) (r : Fin n) : Option (W × Finset (Fin n)) := cutAt G w r (n / 2)

/-- **Equal-sized sides and a global minimum at even order.** The returned side and its
complement each contain half the vertices. When addition preserves order, no other
equal-sized partition has a lower
crossing weight. The algorithm always returns such a witness on a tree of even order.

Source: the weighted bisection objective of Hanaka et al.,
[§3](https://arxiv.org/pdf/2002.12706v2#page=3); attainment on the original tree is proved here. -/
theorem bisect_even (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W] (w : Sym2 (Fin n) → W) (r : Fin n)
    (tree : G.IsTree) (even : Even n) :
    ∃ c S, bisect G w r = some (c,S) ∧ S.card = n / 2 ∧ Sᶜ.card = n / 2 ∧
      boundary w G.edgeFinset S = c ∧ ∀ R : Finset (Fin n), R.card = Rᶜ.card →
        c ≤ boundary w G.edgeFinset R := by
  have spec := cutAt_spec G w r (n / 2); unfold bisect
  cases q : cutAt G w r (n / 2) with
  | none =>
    rw [q] at spec; rcases spec with no | big
    · exact (no tree).elim
    · omega
  | some z =>
    obtain ⟨c,S⟩ := z; rw [q] at spec; obtain ⟨_,size,cost,least⟩ := spec
    obtain ⟨m,hm⟩ := even
    refine ⟨c,S,rfl,size,by rw [card_compl,Fintype.card_fin,size]; omega,cost,?_⟩
    intro R eq; rw [card_compl,Fintype.card_fin] at eq; exact least.2 ⟨R,by omega,rfl⟩

end Cslib.Algorithms.Lean.TreeCardinalityCut
