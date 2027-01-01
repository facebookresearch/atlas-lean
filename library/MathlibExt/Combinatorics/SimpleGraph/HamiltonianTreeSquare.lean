/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.TreeSquareRoot
public import MathlibExt.Combinatorics.SimpleGraph.Square
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Sort
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# Hamiltonian cycles in squares of trees

Delete the leaves only once. The tree is a caterpillar exactly when the remaining vertices form a path;
a singleton spine is allowed. The cycle characterization is for finite trees of order at least
three. The Hamiltonian cycle is in the square, not in the tree.

`hamiltonian_iff` gives both directions. `obstruction_iff` identifies the induced
seven-vertex obstruction. `branch_test` decides Hamiltonicity locally, whereas `tour`
constructs a cycle from a given spine and `solve` also searches for the spine.
-/
namespace SimpleGraph.TreeSquare
open Finset Function
variable {V : Type*} (T : SimpleGraph V)

/-- **Internal vertices of a tree.** A vertex is internal when it has two distinct
neighbors in the original tree. This definition requires neither a vertex order nor a
finiteness instance.

Source: Radoszewski and Rytter, [*Hamiltonian paths in the square of a tree*, §2, p. 2](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=2), for deleting leaves to form the spine. -/
public abbrev Internal (v : V) : Prop := SimpleGraph.TreeSquareRoot.Internal T v

/-- **Spine certificate.** The list is a nonrepeating path of the original graph and its
vertices are exactly those with at least two neighbors. For a tree there is no edge between two
nonconsecutive vertices of this path.

Source: Radoszewski and Rytter, [§2, p. 2](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=2), for the caterpillar spine. -/
@[expose] public def Spine (s : List V) : Prop :=
  s.Nodup ∧ s.IsChain T.Adj ∧ ∀ v, v ∈ s ↔ Internal T v

/-- **Caterpillar condition.** Removing all leaves simultaneously leaves a path, given
here by a list of its vertices. The shape condition is used on trees; the main theorem
separately requires at least three vertices.

Source: Harary and Schwenk, *Trees with Hamiltonian square* (1971; not read; unverified); Radoszewski and Rytter, [§§1–2, pp. 1–2](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=2). -/
@[expose] public def Caterpillar : Prop := ∃ s, Spine T s

private lemma thin {x : V} (h : ¬Internal T x) : (T.neighborSet x).Subsingleton :=
  fun a ha b hb => by by_contra ne; exact h ⟨a, b, ne, ha, hb⟩

/-- **Connectedness after stripping leaves.** Every two internal vertices are joined by
a path using only internal vertices. This is a single deletion of the original leaves,
not repeated leaf stripping.

Source: Radoszewski and Rytter, [§2, p. 2](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=2), for the core of a tree; here preconnectedness suffices even in a general connected graph. -/
public theorem core_preconnected (h : T.Preconnected) :
    (T.induce {x | Internal T x}).Preconnected :=
  h.induce_of_degree_eq_one (fun _ hv => thin T hv)

private lemma stay {x y : V} (p : T.Walk x y) (S : V → Prop)
    (closed : ∀ u v, S u → T.Adj u v → S v) (mem : S x) : S y := by
  induction p with | nil => exact mem | cons e _ ih => exact ih (closed _ _ mem e)

private lemma leaf_center [Fintype V] (conn : T.Connected) (big : 3 ≤ Fintype.card V)
    {x : V} (leaf : ¬Internal T x) : ∃ y, T.Adj x y ∧ Internal T y := by
  classical
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨z, ne⟩ := exists_ne x
  obtain ⟨y, xy⟩ := (conn x z).nonempty_neighborSet_left ne.symm
  refine ⟨y, xy, ?_⟩; by_contra out
  have all (v : V) : v = x ∨ v = y := by
    apply stay T (conn x v).some (fun w => w = x ∨ w = y) _ (Or.inl rfl)
    intro u w eq edge; rcases eq with eq | eq <;> subst u
    · exact Or.inr (thin T leaf edge xy)
    · exact Or.inl (thin T out edge (show T.Adj y x from xy.symm))
  have sub : (univ : Finset V) ⊆ {x, y} := by intro v _; simpa using all v
  have le := card_le_card sub; rw [card_univ] at le; have := card_le_two (a := x) (b := y); omega

private lemma core_exists [Fintype V] (conn : T.Connected) (big : 3 ≤ Fintype.card V) :
    ∃ x, Internal T x := by
  obtain ⟨v⟩ := conn.nonempty; by_cases h : Internal T v; · exact ⟨v, h⟩
  obtain ⟨x, _, cx⟩ := leaf_center T conn big h; exact ⟨x, cx⟩

-- Excising the base vertex from a Hamiltonian cycle leaves a spanning simple path
-- through all the other vertices, whose two ends are independent of any later cut.
private lemma cut_cycle {G : SimpleGraph V} [Fintype V] [DecidableEq V] (big : 3 ≤ Fintype.card V)
    (ham : G.IsHamiltonian) (v : V) : ∃ a b, ∃ p : G.Walk a b, p.IsPath ∧ v ∉ p.support ∧
      ∀ z, z ≠ v → z ∈ p.support := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c, hc⟩ := ham.exists_isHamiltonianCycle v
  let q := c.tail
  have hq : q.IsHamiltonian := hc.isHamiltonian_tail
  have nn : ¬q.Nil := by
    have l := hq.length_add_one_eq; intro empty; have := empty.length_eq_zero; omega
  have eq := q.dropLast_support_concat; rw [← q.support_dropLast nn] at eq
  have nd := hq.isPath.support_nodup; rw [← eq] at nd
  refine ⟨_, _, q.dropLast, hq.isPath.dropLast, ?_, ?_⟩
  · exact fun m => (List.nodup_append.mp nd).2.2 _ m _ (by simp) rfl
  · intro z ne; have m := hq.mem_support z; rw [← eq] at m; simpa [ne] using m

private lemma propagate {G : SimpleGraph V} {D : V → Prop} {v u : V}
    (edge : ∀ x y, x ≠ v → y ≠ v → x ≠ u → y ≠ u → G.Adj x y → (D x ↔ D y))
    {x y} (p : G.Walk x y) (av : v ∉ p.support) (au : u ∉ p.support) : D x ↔ D y := by
  induction p with
  | nil => rfl
  | cons e q ih =>
    simp only [Walk.support_cons, List.mem_cons, not_or] at av au
    exact (edge _ _ (Ne.symm av.1) (fun eq => av.2 (eq ▸ q.start_mem_support))
      (Ne.symm au.1) (fun eq => au.2 (eq ▸ q.start_mem_support)) e).trans (ih av.2 au.2)

private lemma hits_endpoint {G : SimpleGraph V} {D : V → Prop} {v u : V}
    (edge : ∀ x y, x ≠ v → y ≠ v → x ≠ u → y ≠ u → G.Adj x y → (D x ↔ D y))
    {a b z} {p : G.Walk a b} (path : p.IsPath) (av : v ∉ p.support)
    (zm : z ∈ p.support) (d : D z) (zu : z ≠ u) : D a ∨ D b := by
  obtain ⟨q, r, _, _, rfl⟩ := path.mem_support_iff_exists_append.mp zm
  have qv : v ∉ q.support := fun h => av (Walk.support_subset_support_append_left q r h)
  have rv : v ∉ r.support := fun h => av (Walk.support_subset_support_append_right q r h)
  by_cases qu : u ∈ q.support
  · have ru : u ∉ r.support := fun h => path.ne_of_mem_support_of_append zu.symm qu h rfl
    exact Or.inr ((propagate edge r rv ru).mp d)
  · exact Or.inl ((propagate edge q qv qu).mpr d)

private abbrev Off (v : V) := T.induce {a : V | a ≠ v}
private def remote (v u x : V) : Prop := x ≠ u ∧ ∃ (hu : u ≠ v) (hx : x ≠ v),
  (Off T v).Reachable ⟨u, hu⟩ ⟨x, hx⟩
private lemma off_edge {v a b : V} (ha : a ≠ v) (hb : b ≠ v) (h : T.Adj a b) :
    (Off T v).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := (show (Off T v).Adj ⟨a, ha⟩ ⟨b, hb⟩ from h).reachable
private lemma kept {v u a b : V} (hab : T.Adj a b) (h₁ : a ≠ v ∨ b ≠ u) (h₂ : a ≠ u ∨ b ≠ v) :
    (T.deleteEdges {s(v, u)}).Adj a b := by
  simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]; tauto
private lemma gate {v u w : V} (ha : T.IsAcyclic) (hu : T.Adj v u) (hw : T.Adj v w)
    (r : (Off T v).Reachable ⟨u, hu.ne.symm⟩ ⟨w, hw.ne.symm⟩) : u = w := by
  by_contra ne
  have br : T.IsBridge s(v, u) := isAcyclic_iff_forall_adj_isBridge.mp ha hu
  let f : Off T v →g T.deleteEdges {s(v, u)} := ⟨Subtype.val, fun {a b} e =>
    kept T (show T.Adj a.val b.val from e) (.inl a.prop) (.inr b.prop)⟩
  have path : (T.deleteEdges {s(v, u)}).Reachable u w := r.map f
  have vw : (T.deleteEdges {s(v, u)}).Adj v w := kept T hw (.inr (Ne.symm ne)) (.inl hu.ne)
  exact br (vw.reachable.trans path.symm)
private lemma remote_step {v u x y : V} (ha : T.IsAcyclic) (hu : T.Adj v u) (hx : remote T v u x)
    (yu : y ≠ u) (yv : y ≠ v) (e : T.square.Adj x y) : remote T v u y := by
  obtain ⟨xu, uv, xv, r⟩ := hx; refine ⟨yu, uv, yv, r.trans ?_⟩
  rcases ((T.square_adj x y).mp e).2 with adj | ⟨z, xz, zy⟩
  · exact off_edge T xv yv adj
  · have zv : z ≠ v := by intro eq; subst z; exact xu (gate T ha hu xz.symm r).symm
    exact (off_edge T xv zv xz).trans (off_edge T zv yv zy)

/-- **At most two nonleaf branches at any vertex.** A Hamiltonian square has no vertex
with three internal neighbors in the tree. Beyond each such neighbor is a nonempty branch
that can communicate with the rest of the square only through the neighbor or the center.

Source: Radoszewski and Rytter, [§2, p. 2](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=2), for the tree-square characterization of Harary and Schwenk; the branch-cut proof is derived here. -/
public theorem at_most_two [Fintype V] [DecidableEq V] (tree : T.IsTree) (big : 3 ≤ Fintype.card V)
    (ham : T.square.IsHamiltonian) (v : V) : Nat.card {u // T.Adj v u ∧ Internal T u} ≤ 2 := by
  classical
  obtain ⟨a, b, p, path, av, all⟩ := cut_cycle big ham v
  let U := {u : V // T.Adj v u ∧ Internal T u}
  have disj (u w : U) {x} (h : remote T v u.val x) (k : remote T v w.val x) : u = w := by
    obtain ⟨_, _, _, r⟩ := h; obtain ⟨_, _, _, s⟩ := k
    exact Subtype.ext (gate T tree.isAcyclic u.prop.1 w.prop.1 (r.trans s.symm))
  have hit (u : U) : remote T v u.val a ∨ remote T v u.val b := by
    obtain ⟨x, y, ne, ux, uy⟩ := u.prop.2
    have other : ∃ z, T.Adj u.val z ∧ z ≠ v := by
      by_cases xv : x = v; · exact ⟨y, uy, fun e => ne (xv.trans e.symm)⟩
      exact ⟨x, ux, xv⟩
    obtain ⟨z, uz, zv⟩ := other
    have rem : remote T v u.val z := ⟨uz.ne.symm, u.prop.1.ne.symm, zv, off_edge T _ _ uz⟩
    apply hits_endpoint (u := u.val) _ path av (all z zv) rem uz.ne.symm
    intro i j iv jv iu ju e
    exact ⟨fun m => remote_step T tree.isAcyclic u.prop.1 m ju jv e,
      fun m => remote_step T tree.isAcyclic u.prop.1 m iu iv e.symm⟩
  let slot (u : U) := decide (remote T v u.val a)
  have inj : Injective slot := by
    intro u w eq; by_cases l : remote T v u.val a <;> by_cases r : remote T v w.val a
    · exact disj u w l r
    · simp [slot, l, r] at eq
    · simp [slot, l, r] at eq
    · exact disj u w ((hit u).resolve_left l) ((hit w).resolve_left r)
  simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective slot inj

section Rails
private def near (c x : V) : Prop := x = c ∨ T.Adj c x
private def common (x y : V) : Prop := ∃ c, near T c x ∧ near T c y
private lemma square_of_common {x y : V} (h : common T x y) (ne : x ≠ y) : T.square.Adj x y := by
  obtain ⟨c, hx, hy⟩ := h; apply (T.square_adj x y).mpr; refine ⟨ne, ?_⟩
  rcases hx with rfl | h <;> rcases hy with rfl | k
  · contradiction
  · exact Or.inl k
  · exact Or.inl h.symm
  · exact Or.inr ⟨c, h.symm, k⟩

private inductive Segment (R : V → V → Prop) : V → List V → V → Prop where
  | edge {a b} (e : R a b) : Segment R a [] b
  | push {a x xs b} (e : R a x) (s : Segment R x xs b) : Segment R a (x :: xs) b
private lemma catSeg {R : V → V → Prop} {a m b xs ys} (p : Segment R a xs m)
    (q : Segment R m ys b) :
    Segment R a (xs ++ m :: ys) b := by
  induction p with | edge e => exact .push e q | push e _ ih => exact .push e (ih q)
private lemma revSeg {a b xs} (p : Segment (common T) a xs b) :
    Segment (common T) b xs.reverse a := by
  have rev {x y} : common T x y → common T y x := fun ⟨c, h, k⟩ => ⟨c, k, h⟩
  induction p with
  | edge e => exact .edge (rev e)
  | push e _ ih => simpa using catSeg ih (.edge (rev e))
private lemma fan {o b : V} (hb : near T o b) (L : List V) {a : V} (ha : near T o a)
    (leaves : ∀ x ∈ L, T.Adj o x) : Segment (common T) a L b := by
  induction L generalizing a with
  | nil => exact .edge ⟨o, ha, hb⟩
  | cons x xs ih =>
    have hx : near T o x := Or.inr (leaves x (by simp))
    exact .push ⟨o, ha, hx⟩ (ih hx (fun y m => leaves y (by simp [m])))

/-- **Alternating tour through spine blocks.** For each center, first traverse its leaf
list, then visit the next center and traverse the remaining interior in reverse. The initial
center is omitted from this interior list and supplied by the caller to close the cycle.
Empty leaf lists are allowed, including at intermediate centers.

Source: Radoszewski and Rytter, [§2 and Figure 5, pp. 2, 6](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=6), for alternating spine and leaf blocks; the recursive ordering is derived here. -/
@[expose] public def weave (L : List V) (bs : List (V × List V)) : List V :=
  match bs with
  | [] => L
  | b :: rest => L ++ b.1 :: (weave b.2 rest).reverse

private def fits (c : V) (L : List V) : List (V × List V) → Prop
  | [] => ∀ x ∈ L, T.Adj c x
  | b :: bs => (∀ x ∈ L, T.Adj c x) ∧ T.Adj c b.1 ∧ fits b.1 b.2 bs
private lemma weave_seg (bs : List (V × List V)) (c : V) (L : List V) (fit : fits T c L bs)
    {a : V} (ha : near T c a) : Segment (common T) a (weave L bs) c := by
  induction bs generalizing c L a with
  | nil => exact fan T (Or.inl rfl) L ha fit
  | cons b bs ih =>
    obtain ⟨hL, e, tail⟩ := fit; have p := fan T (Or.inr e) L ha hL
    have q := ih b.1 b.2 tail (Or.inr e.symm); exact catSeg p (revSeg T q)
private lemma weave_perm (L : List V) (bs : List (V × List V)) :
    (weave L bs).Perm (L ++ bs.flatMap (fun b => b.1 :: b.2)) := by
  induction bs generalizing L with
  | nil => simp [weave]
  | cons b bs ih =>
    exact (List.Perm.cons b.1 ((List.reverse_perm _).trans (ih b.2))).append_left L
private lemma chain_seg {a b : V} {xs} (seg : Segment (common T) a xs b) (nd : (a :: xs).Nodup)
    (out : b ∉ xs) (ne : xs = [] → a ≠ b) : (a :: (xs ++ [b])).IsChain T.square.Adj := by
  induction seg with
  | edge e => exact List.isChain_cons_cons.mpr ⟨square_of_common T e (ne rfl), .singleton _⟩
  | @push a x xs b e _ ih =>
    obtain ⟨notMem, nxt⟩ := List.nodup_cons.mp nd
    have ax : a ≠ x := fun h => notMem (by simp [h]); have xb : x ≠ b := fun h => out (by simp [h])
    exact List.isChain_cons_cons.mpr ⟨square_of_common T e ax,
      ih nxt (fun h => out (by simp [h])) (fun _ => xb)⟩

end Rails

-- In a finite connected graph of maximum degree two, a longest path covers every vertex.
-- A missed neighbor extends an endpoint. At an internal vertex the path already uses
-- both available neighbors.
private lemma spanning {W : Type*} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
    (hc : G.Connected) (hd : ∀ v, G.degree v ≤ 2) :
    ∃ a b, ∃ p : G.Walk a b, p.IsPath ∧ ∀ v, v ∈ p.support := by
  classical
  let _ := hc.nonempty
  obtain ⟨a, b, p, hp, maxi⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have endClosed {u t} (q : G.Walk u t) (hq : q.IsPath) (l : q.length = p.length)
      {w} (uw : G.Adj u w) : w ∈ q.support := by
    by_contra out; have big := maxi _ _ _ ((Walk.cons_isPath_iff uw.symm q).2 ⟨hq, out⟩)
    simp [l] at big
  refine ⟨a, b, p, hp, ?_⟩; intro z; by_contra hz
  obtain ⟨q⟩ := hc a z
  obtain ⟨d, _, hin, hout⟩ := q.exists_boundary_dart {x | x ∈ p.support} p.start_mem_support hz
  change d.fst ∈ p.support at hin; change d.snd ∉ p.support at hout
  obtain ⟨i, hi, le⟩ := Walk.mem_support_iff_exists_getVert.mp hin
  have edge : G.Adj (p.getVert i) d.snd := hi ▸ d.adj
  by_cases s : i = 0
  · subst i; exact hout (endClosed p hp rfl (by simpa using edge))
  by_cases e : i = p.length
  · subst i
    have m := endClosed p.reverse hp.reverse (by simp) (by simpa using edge : G.Adj b d.snd)
    exact hout (by simpa using m)
  have eq : p.toSubgraph.neighborSet (p.getVert i) = G.neighborSet (p.getVert i) := by
    apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset _)
    rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two s (by omega), G.ncard_neighborSet]; apply hd
  have m : d.snd ∈ p.toSubgraph.neighborSet (p.getVert i) := eq.symm ▸ edge
  exact hout (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert m.symm))

/-- **Local recognition of the caterpillar spine.** In a finite tree of order at least
three it suffices that every internal vertex have at most two internal neighbors. The
connected core then has a simple path containing all its vertices.

Source: Radoszewski and Rytter, [§2, p. 2](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=2), for the path core; the local recognition proof is derived here. -/
public theorem spine_of_bound [Fintype V] (tree : T.IsTree) (big : 3 ≤ Fintype.card V)
    (bound : ∀ v, Internal T v → Nat.card {u // T.Adj v u ∧ Internal T u} ≤ 2) : Caterpillar T := by
  classical
  let S := {x | Internal T x}; let H := T.induce S
  obtain ⟨v, iv⟩ := core_exists T tree.connected big; let _ : Nonempty S := ⟨⟨v, iv⟩⟩
  have conn : H.Connected := ⟨core_preconnected T tree.connected.preconnected⟩
  have deg (v : S) : H.degree v ≤ 2 := by
    let e : H.neighborSet v ≃ {u // T.Adj v.val u ∧ Internal T u} :=
      ⟨fun u => ⟨u.val.val, u.prop, u.val.prop⟩, fun u => ⟨⟨u.val, u.prop.2⟩, u.prop.1⟩,
        fun _ => rfl, fun _ => rfl⟩
    have n := Nat.card_congr e; rw [Nat.card_eq_fintype_card] at n
    exact (H.card_neighborSet_eq_degree _).symm.trans_le (n.trans_le (bound _ v.prop))
  obtain ⟨a, b, p, path, all⟩ := spanning conn deg
  let emb : H ↪g T := Embedding.induce S
  let q := p.map emb.toHom
  refine ⟨q.support, (path.map emb.injective).support_nodup, q.isChain_adj_support, ?_⟩
  intro x; change x ∈ (p.map _).support ↔ _; rw [Walk.support_map, List.mem_map]
  constructor
  · rintro ⟨s, _, rfl⟩; exact s.prop
  · intro m; exact ⟨⟨x, m⟩, all _, rfl⟩

section Construction
variable [DecidableEq V] [DecidableRel T.Adj]

/-- **Leaves attached to one spine center.** The enumeration fixes only the order within
a leaf block. Excluding all centers lets the same construction work at spine endpoints and
at centers with no attached leaves.

Source: Radoszewski and Rytter, [§2, p. 2 and Lemma 1, p. 6](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=6), for the blocks of leaves along a spine. -/
@[expose] public def leafBlock (spine vertices : List V) (c : V) : List V :=
  vertices.filter fun x => decide (x ∉ spine ∧ T.Adj c x)

/-- **Constructing the closed tour.** Given the spine and a duplicate-free enumeration
of all vertices, alternate the spine centers and their leaf blocks. The returned list
includes the initial center a second time to make closure explicit.

Source: Radoszewski and Rytter, [§2, Lemma 1 and Figure 5, p. 6](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=6), for the tour order. -/
@[expose] public def tour (spine vertices : List V) : List V :=
  match spine with
  | [] => []
  | c :: s =>
    let L := leafBlock T spine vertices
    c :: (weave (L c) (s.map fun d => (d, L d)) ++ [c])

/-- **Closed Hamiltonian tour certificate.** The first and last entries agree; each
successive pair is adjacent in the square; and, after discarding the repeated start, the
list contains every vertex exactly once. At least three distinct vertices are required.

Source: Radoszewski and Rytter, [§2, pp. 2, 6](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=2), for square Hamiltonian cycles. -/
@[expose] public def Valid (l : List V) : Prop := ∃ h : l ≠ [], l.head h = l.getLast h ∧
  l.IsChain T.square.Adj ∧ l.tail.Nodup ∧ (∀ x, x ∈ l.tail) ∧ 3 ≤ l.length - 1

omit [DecidableEq V] [DecidableRel T.Adj] in
private lemma fit_map (L : V → List V) (h : ∀ c, ∀ x ∈ L c, T.Adj c x)
    (s : List V) {c : V} (ch : (c :: s).IsChain T.Adj) :
    fits T c (L c) (s.map fun d => (d, L d)) := by
  induction s generalizing c with
  | nil => exact h c
  | cons d s ih =>
    exact ⟨h c, (List.isChain_cons_cons.mp ch).1, ih (List.isChain_cons_cons.mp ch).2⟩

/-- **Correctness of the spine-to-tour construction.** Use a duplicate-free enumeration
of all vertices and a certified spine of a connected graph on at least three vertices. Any
order of the leaves within each block then gives a Hamiltonian cycle of the square.

Source: Radoszewski and Rytter, [§2, Lemma 1, p. 6](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=6), for arbitrary leaf permutations in the two alternating orders. -/
public theorem tour_valid [Fintype V] (conn : T.Connected) (big : 3 ≤ Fintype.card V)
    {spine vertices : List V}
    (sp : Spine T spine) (nd : vertices.Nodup) (full : ∀ x, x ∈ vertices) :
    Valid T (tour T spine vertices) := by
  classical
  obtain ⟨good, chain, mem⟩ := sp
  cases spine with
  | nil => obtain ⟨v, iv⟩ := core_exists T conn big; exact (List.not_mem_nil ((mem v).mpr iv)).elim
  | cons c s =>
    let L := leafBlock T (c :: s) vertices
    let bs := s.map fun d => (d, L d)
    let m := weave (L c) bs
    let chunk (d : V) := d :: L d
    have spec (d x : V) : x ∈ L d ↔ x ∉ c :: s ∧ T.Adj d x := by simp [L, leafBlock, full x]
    have goodChunk (d : V) : (chunk d).Nodup := List.nodup_cons.mpr
      ⟨fun h => ((spec d d).mp h).2.ne rfl, nd.filter _⟩
    have overlap {x d e : V} (hd : d ∈ c :: s) (he : e ∈ c :: s)
        (a : x ∈ chunk d) (b : x ∈ chunk e) : d = e := by
      rcases List.mem_cons.mp a with rfl | xd
      · rcases List.mem_cons.mp b with rfl | xe; · rfl
        exact (((spec e _).mp xe).1 hd).elim
      rcases List.mem_cons.mp b with rfl | xe
      · exact (((spec d _).mp xd).1 he).elim
      have h₁ := (spec d x).mp xd; have h₂ := (spec e x).mp xe
      exact thin T (fun internal => h₁.1 ((mem x).mpr internal)) h₁.2.symm h₂.2.symm
    have disj : (c :: s).Pairwise (fun d e => (chunk d).Disjoint (chunk e)) :=
      good.imp_of_mem (fun {d e} hd he ne x a b => ne (overlap hd he a b))
    have blocks_nd := (List.nodup_flatMap (f := chunk)).mpr ⟨fun d _ => goodChunk d, disj⟩
    have cover (x : V) : x ∈ (c :: s).flatMap chunk := by
      by_cases i : Internal T x
      · exact List.mem_flatMap.mpr ⟨x, (mem x).mpr i, List.mem_cons_self ..⟩
      · obtain ⟨d, xd, id⟩ := leaf_center T conn big i
        have leaf : x ∈ L d := (spec d x).mpr ⟨fun z => i ((mem x).mp z), xd.symm⟩
        exact List.mem_flatMap.mpr ⟨d, (mem d).mpr id, List.mem_cons_of_mem _ leaf⟩
    have perm : (c :: m).Perm ((c :: s).flatMap chunk) := by
      simpa [m, bs, chunk, List.flatMap_map, Function.comp_def]
        using List.Perm.cons c (weave_perm (L c) bs)
    have order_nd := perm.nodup_iff.mpr blocks_nd
    have all (x) := perm.symm.subset (cover x)
    have size : (c :: m).length = Fintype.card V := by
      have covered : (c :: m).toFinset = univ := eq_univ_of_forall fun x =>
        List.mem_toFinset.mpr (all x)
      rw [← List.toFinset_card_of_nodup order_nd, covered, card_univ]
    have non : m ≠ [] := by rintro e; rw [e] at size; simp at size; omega
    have seg : Segment (common T) c m c := weave_seg T bs c (L c)
      (fit_map T L (fun d x h => ((spec d x).mp h).2) s chain) (Or.inl rfl)
    have closed := chain_seg T seg order_nd (List.nodup_cons.mp order_nd).1
      (fun eq => (non eq).elim)
    change Valid T (c :: (m ++ [c])); refine ⟨List.cons_ne_nil _ _, ?_, closed, ?_, ?_, ?_⟩
    · simp
    · exact List.perm_append_comm.nodup_iff.mp (show ([c] ++ m).Nodup from order_nd)
    · intro x; simpa [or_comm] using all x
    · simp only [List.length_cons, List.length_append] at *; omega

end Construction

/-- **Harary–Schwenk characterization of Hamiltonian tree squares.** For a finite tree
on at least three vertices the graph square has a Hamiltonian cycle exactly when removal
of its leaves leaves a path (including the one-vertex path).

Source: F. Harary and A. Schwenk, *Trees with Hamiltonian square*, Mathematika 18 (1971), 138–140 (not read; unverified). J. Radoszewski and W. Rytter, [*Hamiltonian paths in the square of a tree*, §§1–2, pp. 1–2](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=2), for the cycle characterization. -/
public theorem hamiltonian_iff [Fintype V] [DecidableEq V] (tree : T.IsTree)
    (big : 3 ≤ Fintype.card V) :
    T.square.IsHamiltonian ↔ Caterpillar T := by
  classical
  constructor
  · intro ham; exact spine_of_bound T tree big (fun v _ => at_most_two T tree big ham v)
  · rintro ⟨s, sp⟩; obtain ⟨ne, cl, ch, nd, all, len⟩ := tour_valid T tree.connected big sp
      (Finset.nodup_toList (univ : Finset V)) (fun x => Finset.mem_toList.mpr (mem_univ x))
    exact IsHamiltonian.of_cyclic_list T.square _ ne cl ch nd all len

/-- **Internal-neighbor test for Hamiltonian tree squares.** Count only neighbors which
are themselves internal in the original tree. There is no bound of two on the ordinary
degree: for example, a star can have arbitrarily many leaves.

Source: Radoszewski and Rytter, [§2, pp. 2, 6](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=2), for the caterpillar characterization; the local certificate follows from the branch and spine arguments here. -/
public theorem local_iff [Fintype V] [DecidableEq V] (tree : T.IsTree) (big : 3 ≤ Fintype.card V) :
    T.square.IsHamiltonian ↔ ∀ v, Nat.card {u // T.Adj v u ∧ Internal T u} ≤ 2 :=
  ⟨fun h => at_most_two T tree big h, fun h => (hamiltonian_iff T tree big).mpr
    (spine_of_bound T tree big (fun v _ => h v))⟩

/-- **The once-subdivided claw.** The central vertex is `none`. Arm `i` has the two edges
from the center to `(i,false)` and from `(i,false)` to `(i,true)`.

Source: Radoszewski and Rytter, [§1, pp. 1–2](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=1), for the subdivided-claw obstruction. -/
@[expose] public def fork : SimpleGraph (Option (Fin 3 × Bool)) where
  Adj
    | none, none => False
    | none, some (_, b) | some (_, b), none => b = false
    | some (i, b), some (j, c) => i = j ∧ b ≠ c
  symm := ⟨by rintro (_ | ⟨i, b⟩) (_ | ⟨j, c⟩) h <;> first | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (_ | ⟨i, b⟩) h; · exact h
                  exact h.2 rfl⟩

/-- **Decidable adjacency of the subdivided claw.** Check the center and the arm index
of each endpoint to determine adjacency.

Source: Radoszewski and Rytter, [§1, pp. 1–2](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=1), for the subdivided claw. -/
public instance forkDecidable : DecidableRel fork.Adj := by
  rintro (_ | ⟨i, b⟩) (_ | ⟨j, c⟩) <;> dsimp [fork] <;> infer_instance

private lemma fork_tree : fork.IsTree := isTree_iff_connected_and_card.mpr ⟨by decide +kernel, by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide +kernel⟩

private lemma embed_in_forest {A : Type*} {G : SimpleGraph A} (hg : G.IsTree) (acyc : T.IsAcyclic)
    (f : G →g T) (inj : Injective f) : Nonempty (G ↪g T) := by
  let e : A ↪ V := ⟨f, inj⟩
  have sub : G ≤ T.comap e := fun _ _ adj => f.map_adj adj
  have eq := (isTree_iff_maximal_isAcyclic.mp hg).2.2 (acyc.of_comap e) sub
  exact ⟨⟨e, fun {a b} => show (T.comap e).Adj a b ↔ G.Adj a b from
    ⟨fun h => eq h, fun h => sub h⟩⟩⟩

private lemma fork_of_three (acyc : T.IsAcyclic) (v : V)
    (u : Fin 3 ↪ V) (vu : ∀ i, T.Adj v (u i)) (int : ∀ i, Internal T (u i)) :
    Nonempty (fork ↪g T) := by
  classical
  have more (i : Fin 3) : ∃ w, T.Adj (u i) w ∧ w ≠ v := by
    obtain ⟨a, b, ne, ua, ub⟩ := int i; by_cases av : a = v
    · exact ⟨b, ub, fun eq => ne (av.trans eq.symm)⟩
    · exact ⟨a, ua, av⟩
  choose w uw wv using more
  let val (i : Fin 3) (b : Bool) := if b then w i else u i
  let f : Option (Fin 3 × Bool) → V := fun a => a.elim v (fun p => val p.1 p.2)
  have nv (i b) : val i b ≠ v := by
    cases b with | false => exact (vu i).ne.symm | true => exact wv i
  have path (i b) : (Off T v).Reachable ⟨u i, (vu i).ne.symm⟩ ⟨val i b, nv i b⟩ := by
    cases b with | false => exact .refl _ | true => exact off_edge T _ _ (uw i)
  have inj : Injective f := by
    rintro (_ | ⟨i, b⟩) (_ | ⟨j, c⟩) eq
    · rfl
    · exact (nv j c eq.symm).elim
    · exact (nv i b eq).elim
    · change val i b = val j c at eq
      have subEq : (⟨val i b, nv i b⟩ : {x // x ≠ v}) = ⟨val j c, nv j c⟩ := Subtype.ext eq
      have h := path j c; rw [← subEq] at h
      have ij := u.injective (gate T acyc (vu i) (vu j) ((path i b).trans h.symm)); subst j
      cases b <;> cases c <;>
        first | rfl | exact ((uw i).ne eq).elim | exact ((uw i).ne eq.symm).elim
  let map : fork →g T := ⟨f, by
    rintro (_ | ⟨i, b⟩) (_ | ⟨j, c⟩) edge
    · contradiction
    · change c = false at edge; subst c; exact vu j
    · change b = false at edge; subst b; exact (vu i).symm
    · obtain ⟨ij, bc⟩ := edge; subst j; cases b <;> cases c <;>
        first | contradiction | exact uw i | exact (uw i).symm⟩
  exact embed_in_forest T fork_tree acyc map inj

/-- **Forbidden induced subdivided claw.** A finite tree on at least three vertices has
a non-Hamiltonian square exactly when it contains an induced copy of the seven-vertex
once-subdivided claw. Each outer arm lives in a different component off the branch center.

Source: Radoszewski and Rytter, [§§1–2, pp. 1–2](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=1), for the subdivided claw and tree-square results; the explicit induced embedding is derived here. -/
public theorem obstruction_iff [Fintype V] [DecidableEq V] (tree : T.IsTree)
    (big : 3 ≤ Fintype.card V) :
    ¬T.square.IsHamiltonian ↔ Nonempty (fork ↪g T) := by
  classical
  rw [local_iff T tree big]; constructor
  · intro no; push Not at no; obtain ⟨v, large⟩ := no
    let U := {u // T.Adj v u ∧ Internal T u}
    have enough : Fintype.card (Fin 3) ≤ Fintype.card U := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact large
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le enough
    exact fork_of_three T tree.isAcyclic v (e.trans (Function.Embedding.subtype _))
      (fun i => (e i).prop.1) (fun i => (e i).prop.2)
  · rintro ⟨f⟩ bound
    let v := f none
    have vu (i : Fin 3) : T.Adj v (f (some (i, false))) :=
      f.toHom.map_adj (show fork.Adj none (some (i, false)) from rfl)
    have inside (i : Fin 3) : Internal T (f (some (i, false))) :=
      ⟨v, f (some (i, true)), f.injective.ne (by simp), (vu i).symm,
        f.toHom.map_adj (show fork.Adj (some (i, false)) (some (i, true)) from ⟨rfl, by decide⟩)⟩
    let e (i : Fin 3) : {u // T.Adj v u ∧ Internal T u} := ⟨_, vu i, inside i⟩
    have inj : Injective e := fun i j eq =>
      (Prod.mk.inj (Option.some.inj (f.injective (congrArg Subtype.val eq)))).1
    have lower := Fintype.card_le_of_injective e inj
    have upper := bound v; rw [Nat.card_eq_fintype_card] at upper
    simp only [Fintype.card_fin] at lower; omega

section Verify
variable [Fintype V] [DecidableEq V] [DecidableRel T.Adj]

/-- **Counting internal neighbors.** A neighbor is internal when it has at least two
neighbors of its own. This counts branches continuing beyond one edge, not leaves.

Source: Radoszewski and Rytter, [§2, p. 2](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=2), for the nonleaf spine; the local test is derived here. -/
@[expose] public def branches (v : V) := ((T.neighborFinset v).filter fun u => 2 ≤ T.degree u).card

omit [DecidableEq V] in
/-- **Internality is degree at least two.** This makes the witness-based definition usable
with finite degree calculations in the original graph.

Source: Radoszewski and Rytter, [§2, p. 2](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=2), for removing the leaves. -/
public theorem internal_degree (v : V) : Internal T v ↔ 2 ≤ T.degree v := by
  change _ ↔ 1 < (T.neighborFinset v).card; rw [one_lt_card_iff]
  constructor
  · rintro ⟨a, b, n, e, f⟩
    exact ⟨a, b, (T.mem_neighborFinset ..).mpr e, (T.mem_neighborFinset ..).mpr f, n⟩
  · rintro ⟨a, b, e, f, n⟩
    exact ⟨a, b, n, (T.mem_neighborFinset ..).mp e, (T.mem_neighborFinset ..).mp f⟩

omit [DecidableEq V] in
private lemma branch_count (v : V) : branches T v = Nat.card {u // T.Adj v u ∧ Internal T u} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; unfold branches; congr 1; ext u
  simp only [mem_filter, mem_univ, true_and, mem_neighborFinset, internal_degree]

/-- **Finite local decision procedure.** For a tree of order at least three, testing the
number of internal neighbors at every vertex decides Hamiltonicity of its square. The test
requires neither a search through cycles nor the construction of the square.

Source: Harary and Schwenk, *Trees with Hamiltonian square* (1971; not read; unverified); Radoszewski and Rytter, [§2, p. 2](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=2); verification of this implementation is derived here. -/
public theorem branch_test (tree : T.IsTree) (big : 3 ≤ Fintype.card V) :
    (∀ v, branches T v ≤ 2) ↔ T.square.IsHamiltonian := by
  simp_rw [branch_count, local_iff T tree big]

/-- **Checking a proposed spine.** Verify the absence of repeated vertices, original-tree
adjacency of consecutive entries, and that the covered vertices are exactly those of
degree at least two.

Source: Radoszewski and Rytter, [§2, p. 2](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=2); this finite spine certificate is derived here. -/
@[expose] public def checkSpine (s : List V) : Bool := decide
  (s.Nodup ∧ s.IsChain T.Adj ∧ ∀ v, v ∈ s ↔ 2 ≤ T.degree v)

/-- **Spine checker correctness.** The Boolean test is sound and complete for the
mathematical nonleaf-spine certificate.

Source: Radoszewski and Rytter, [§2, p. 2](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=2), for the spine definition. -/
public theorem checkSpine_spec (s : List V) : checkSpine T s = true ↔ Spine T s := by
  simp only [checkSpine, decide_eq_true_eq, Spine, internal_degree]

/-- **Cyclic-order verifier for the square.** Check the closed list directly against the
original graph's one- or two-step adjacency criterion. Reject repeated internal entries,
missing vertices, and the spurious two-vertex closed traversal.

Source: Radoszewski and Rytter, [§2, pp. 2, 6](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=6); this finite cycle test is derived here. -/
@[expose] public def checkTour (l : List V) : Bool :=
  l ≠ [] && l.head? == l.getLast? && decide (l.IsChain (fun x y => x ≠ y ∧
    (T.Adj x y ∨ ∃ w, T.Adj x w ∧ T.Adj w y))) && decide l.tail.Nodup &&
    decide (∀ x, x ∈ l.tail) && decide (3 ≤ l.length - 1)

/-- **Correctness of cycle-order verification.** An accepted order satisfies all the
requirements for converting it into a Mathlib Hamiltonian cycle witness.

Source: Radoszewski and Rytter, [§2, pp. 2, 6](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=6); the verifier is derived here. -/
public theorem checkTour_spec (l : List V) : checkTour T l = true ↔ Valid T l := by
  by_cases h : l = []; · subst l; simp [checkTour, Valid]
  simp only [checkTour, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.head?_eq_some_head h,
    List.getLast?_eq_some_getLast h, Option.some.injEq, Valid]
  constructor
  · rintro ⟨⟨⟨⟨⟨ne, eq⟩, ch⟩, nd⟩, all⟩, len⟩; exact ⟨ne, eq, ch, nd, all, len⟩
  · rintro ⟨ne, eq, ch, nd, all, len⟩; exact ⟨⟨⟨⟨⟨ne, eq⟩, ch⟩, nd⟩, all⟩, len⟩

/-- **End-to-end verification of the constructed tour.** A successful spine certificate
and a duplicate-free full enumeration suffice to generate an accepted square-cycle
certificate on a finite tree of order at least three.

Source: Radoszewski and Rytter, [§2, Lemma 1, p. 6](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=6); this composition is derived here. -/
public theorem verified_tour (tree : T.IsTree) (big : 3 ≤ Fintype.card V) {s vertices : List V}
    (sp : checkSpine T s = true) (nd : vertices.Nodup) (all : ∀ x, x ∈ vertices) :
    checkTour T (tour T s vertices) = true :=
  (checkTour_spec T _).mpr (tour_valid T tree.connected big ((checkSpine_spec T _).mp sp) nd all)

end Verify

section Generator
variable [Fintype V] [DecidableEq V] [DecidableRel T.Adj]

/-- **Search for a nonleaf spine ordering.** Given an enumeration of the vertices, try
permutations only of the internal vertices. This is a finite witness generator; the local
two-neighbor test does not require a permutation search.

Source: Radoszewski and Rytter, [§2, p. 2](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=2), for the caterpillar spine; this exhaustive witness search is derived here. -/
@[expose] public def findSpine (vertices : List V) : Option (List V) :=
  ((vertices.filter (fun v => decide (2 ≤ T.degree v))).permutations).find? (checkSpine T)

private lemma selected {s vertices : List V} (eq : findSpine T vertices = some s) : Spine T s :=
  (checkSpine_spec T s).mp (List.find?_some eq)

private lemma found (vertices : List V) (nd : vertices.Nodup) (full : ∀ x, x ∈ vertices)
    (cat : Caterpillar T) : ∃ s, findSpine T vertices = some s := by
  obtain ⟨s, good, chain, mem⟩ := cat
  let L := vertices.filter (fun v => decide (2 ≤ T.degree v))
  have perm : s.Perm L := (List.perm_ext_iff_of_nodup good (nd.filter _)).mpr (fun x => by
    simp [full x, mem x, internal_degree])
  have ok := (checkSpine_spec T s).mpr (show Spine T s from ⟨good, chain, mem⟩)
  cases eq : findSpine T vertices with
  | some u => exact ⟨u, rfl⟩
  | none =>
    change L.permutations.find? (checkSpine T) = none at eq
    have no := List.find?_eq_none.mp eq s (List.mem_permutations.mpr perm); simp_all

/-- **Generate a Hamiltonian cycle order for a tree square.** Find the nonleaf spine,
then weave the leaf blocks into a closed tour. The supplied vertex list can use any order
as long as it enumerates the carrier without repetition.

Source: Radoszewski and Rytter, [§2 and Figure 5, pp. 2, 6](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=6); this composition is derived here. -/
@[expose] public def solve (vertices : List V) : Option (List V) :=
  (findSpine T vertices).map (fun s => tour T s vertices)

/-- **Generated cycle orders pass the direct verifier.** On a finite tree of order at least
three, given a repetition-free enumeration of all vertices, a returned order certifies an
actual Hamiltonian cycle in the square.

Source: Radoszewski and Rytter, [§2, p. 6](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=6); generator correctness is derived here. -/
public theorem solve_sound (tree : T.IsTree) (big : 3 ≤ Fintype.card V) {vertices l : List V}
    (nd : vertices.Nodup) (full : ∀ x, x ∈ vertices) (eq : solve T vertices = some l) :
    checkTour T l = true := by
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp eq
  exact (checkTour_spec T _).mpr (tour_valid T tree.connected big (selected T hs) nd full)

/-- **Completeness of tour generation.** On a finite tree of order at least three, supply
a list containing each vertex exactly once. The algorithm then returns a closed order exactly
when the square has a Hamiltonian cycle. Only with these hypotheses does `none` certify
nonexistence.

Source: Harary and Schwenk, *Trees with Hamiltonian square* (1971; not read; unverified); Radoszewski and Rytter, [§2, p. 2](https://files-cdn.cnblogs.com/files/clrs97/isaac2011_rytter.pdf#page=2); this generator's completeness follows from the characterization. -/
public theorem solve_spec (tree : T.IsTree) (big : 3 ≤ Fintype.card V) (vertices : List V)
    (nd : vertices.Nodup) (full : ∀ x, x ∈ vertices) :
    (∃ l, solve T vertices = some l) ↔ T.square.IsHamiltonian := by
  rw [hamiltonian_iff T tree big]; constructor
  · rintro ⟨l, eq⟩; obtain ⟨s, eq, _⟩ := Option.map_eq_some_iff.mp eq; exact ⟨s, selected T eq⟩
  · intro cat; obtain ⟨s, eq⟩ := found T vertices nd full cat
    exact ⟨tour T s vertices, by simp [solve, eq]⟩

end Generator
end SimpleGraph.TreeSquare
