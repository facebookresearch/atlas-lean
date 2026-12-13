/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import MathlibExt.Combinatorics.SimpleGraph.Bridgeless
import Mathlib.Tactic

/-!
# Minimum simple augmentation of a tree to bridge connectivity

For a finite simple tree on at least three vertices, minimize the number of edges added
from among all missing simple edges. Each leaf needs an added incidence, so at least half
the number of leaves (rounded up) are needed. To attain this bound, pair slots covering the
leaves so as to maximize the number of tree-edge cuts crossed. An uncrossed cut has a pair
on each side: exchanging their partners covers this cut without uncovering another. Some
optimum uses only leaf-to-leaf links; other feasible and even optimal sets need not.
-/

@[expose] public section

namespace SimpleGraph.TreeAugmentation

open Finset

variable {V : Type*} {T : SimpleGraph V}

/- **Leaves of a tree as a vertex set.** A vertex is a leaf when it has a unique
neighbor. On a finite graph this is equivalent to degree one; an isolated vertex is
not counted as a leaf.

Source: Marx and Végh, [§3, p. 9](https://arxiv.org/pdf/1304.6593v2#page=9), for the leaf
incidence obstruction in tree augmentation. -/
local notation "leaves" =>
  (fun (T : SimpleGraph _) => Set.ofPred (fun x => ExistsUnique (SimpleGraph.Adj T x)))

/-- **Graph after adding simple links.** The finite set contains unordered endpoint
pairs. Take the union of the old graph and the simple graph on these pairs; legality
and newness of the links are imposed separately in the minimum theorem.

Source: Marx and Végh, [§3, p. 9](https://arxiv.org/pdf/1304.6593v2#page=9), for tree augmentation.
The unrestricted unit-cost simple-link setting is used here. -/
def augmented (T : SimpleGraph V) (F : Finset (Sym2 V)) := T ⊔ fromEdgeSet (F : Set (Sym2 V))

private abbrev rel (T : SimpleGraph V) (e : Sym2 V) := (T.deleteEdges {e}).Reachable

-- Every vertex can reach at least one endpoint after deleting one edge.
private theorem sides (tree : T.IsTree) (u v z : V) :
    rel T s(u,v) u z ∨ rel T s(u,v) v z := by
  have step {a b} (h : T.Adj a b) (prev : rel T s(u,v) u a ∨ rel T s(u,v) v a) :
      rel T s(u,v) u b ∨ rel T s(u,v) v b := by
    by_cases eq : s(a,b) = s(u,v)
    · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr .rfl
      · exact Or.inl .rfl
    · have edge : (T.deleteEdges {s(u,v)}).Adj a b := deleteEdges_adj.mpr ⟨h,eq⟩
      exact prev.imp (·.trans edge.reachable) (·.trans edge.reachable)
  have aux {b : V} (r : Relation.ReflTransGen T.Adj u b) : rel T s(u,v) u b ∨ rel T s(u,v) v b := by
    induction r with
    | refl => exact .inl .rfl
    | tail _ h ih => exact step h ih
  exact aux ((reachable_iff_reflTransGen ..).mp (tree.connected u z))

private theorem path_dist (tree : T.IsTree) {u v : V} {p : T.Walk u v} (hp : p.IsPath) :
    p.length = T.dist u v := by
  obtain ⟨q,len⟩ := tree.connected.exists_walk_length_eq_dist u v
  have eq : p = q := (tree.existsUnique_path u v).unique hp (q.isPath_of_length_eq_dist len)
  exact eq ▸ len

-- A most distant vertex on the u side, measured from v, is a leaf of the original tree.
private theorem side_leaf [Finite V] (tree : T.IsTree) {u v : V} (uv : T.Adj u v) :
    ∃ x ∈ leaves T, rel T s(u,v) u x := by
  classical
  let F := {x | rel T s(u,v) u x}.toFinite.toFinset
  have inside (x : V) : x ∈ F ↔ rel T s(u,v) u x := Set.Finite.mem_toFinset _
  obtain ⟨x,hx,far⟩ := F.exists_max_image (T.dist v) ⟨u,(inside u).mpr .rfl⟩
  have sep : ¬rel T s(u,v) u v :=
    isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp tree.isAcyclic uv)
  have xv : x ≠ v := fun eq => sep (eq ▸ (inside x).mp hx)
  obtain ⟨p,len⟩ := tree.connected.exists_walk_length_eq_dist v x
  have hp := p.isPath_of_length_eq_dist len
  refine ⟨x,⟨p.penultimate,(p.adj_penultimate (Walk.not_nil_of_ne xv.symm)).symm,?_⟩,
    (inside x).mp hx⟩
  intro w xw; apply tree.isAcyclic.eq_penultimate_of_adj_end hp xw; by_contra out
  have wv : w ≠ v := fun eq => out (eq ▸ p.start_mem_support)
  have ne : s(x,w) ≠ s(u,v) := fun eq =>
    (Sym2.eq_iff.mp eq).elim (fun h => wv h.2) (fun h => xv h.1)
  have r := ((inside x).mp hx).trans ((deleteEdges_adj.mpr ⟨xw,ne⟩).reachable)
  have le := far w ((inside w).mpr r)
  have length := path_dist tree (hp.concat out xw)
  rw [Walk.length_concat,len] at length; omega

private lemma leaf_nonadj (tree : T.IsTree) (order : 3 ≤ Nat.card V) {x y : V}
    (hx : x ∈ leaves T) (hy : y ∈ leaves T) : ¬T.Adj x y := by
  classical
  intro xy; obtain ⟨_,_,ux⟩ := hx; obtain ⟨_,_,uy⟩ := hy
  have all (z : V) : z = x ∨ z = y := by
    have r := (reachable_iff_reflTransGen ..).mp (tree.connected x z)
    induction r with
    | refl => exact Or.inl rfl
    | tail _ h ih =>
      rcases ih with rfl | rfl
      · exact Or.inr ((ux _ h).trans (ux _ xy).symm)
      · exact Or.inl ((uy _ h).trans (uy _ xy.symm).symm)
  have eq : (Set.univ : Set V) = {x,y} := Set.eq_univ_of_forall all |>.symm
  have sz := congrArg Set.ncard eq
  rw [Set.ncard_univ,Set.ncard_pair xy.ne] at sz; omega

-- Two walks in distinct components of T-e cannot both be broken by the same deletion f:
-- otherwise f occurs on both walks, providing a common vertex.
private lemma at_least_one {e f : Sym2 V} {a b c d : V} (ab : rel T e a b) (cd : rel T e c d)
    (ac : ¬ rel T e a c) : rel T f a b ∨ rel T f c d := by
  classical
  obtain ⟨p⟩ := ab; obtain ⟨q⟩ := cd
  by_contra! no
  let p' := p.mapLe (deleteEdges_le (G := T) {e})
  let q' := q.mapLe (deleteEdges_le (G := T) {e})
  have pf := Walk.mem_edges_of_not_reachable_deleteEdges p' no.1
  have qf := Walk.mem_edges_of_not_reachable_deleteEdges q' no.2
  rw [show p'.edges = p.edges from Walk.edges_mapLe_eq_edges _ p] at pf
  rw [show q'.edges = q.edges from Walk.edges_mapLe_eq_edges _ q] at qf
  obtain ⟨s,t⟩ := f
  exact ac (((p.takeUntil s (p.fst_mem_support_of_mem_edges pf)).reachable).trans
    (q.takeUntil s (q.fst_mem_support_of_mem_edges qf)).reachable.symm)

private lemma keep_crossing {e f : Sym2 V} {a b c d : V}
    (ab : rel T e a b) (cd : rel T e c d) (ac : ¬ rel T e a c)
    (old : ¬rel T f a b ∨ ¬rel T f c d) : ¬rel T f a d ∨ ¬rel T f c b := by
  by_contra! both
  rcases at_least_one ab cd ac (f := f) with h | h
  · exact old.elim (· h) (· (both.2.trans (h.symm.trans both.1)))
  · exact old.elim (· (both.1.trans (h.symm.trans both.2))) (· h)

private def Hits {k : ℕ} (a b : Fin k → leaves T) : Prop :=
  ∀ x : leaves T, ∃ i, a i = x ∨ b i = x

private noncomputable def covered [Finite V] {k : ℕ} (a b : Fin k → leaves T) : Finset (Sym2 V) :=
  by classical exact T.edgeSet.toFinite.toFinset.filter fun e => ∃ i, ¬rel T e (a i) (b i)

private lemma mem_covered [Finite V] {k : ℕ} {a b : Fin k → leaves T} {e : Sym2 V} :
    e ∈ covered a b ↔ e ∈ T.edgeSet ∧ ∃ i, ¬rel T e (a i) (b i) := by
  classical simp [covered]

-- Swapping two partners preserves valid leaves and can only increase the number of
-- crossed cuts when the two old links lie on opposite sides of an uncrossed cut.
private theorem cross_all [Finite V] {k : ℕ} (tree : T.IsTree) {a b : Fin k → leaves T}
    (hits : Hits a b) (maximal : ∀ d : Fin k → leaves T, Hits a d →
      (covered a d).card ≤ (covered a b).card) {u v : V} (uv : T.Adj u v) :
    ∃ i, ¬rel T s(u,v) (a i) (b i) := by
  classical
  by_contra! none
  let e := s(u,v)
  have sep : ¬rel T e u v := isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp tree.isAcyclic uv)
  have findSide (t : V) (ex : ∃ x ∈ leaves T, rel T e t x) : ∃ i, rel T e t (a i) := by
    obtain ⟨x, leaf, rx⟩ := ex
    obtain ⟨i, hi | hi⟩ := hits ⟨x,leaf⟩
    · exact ⟨i, by rw [hi]; exact rx⟩
    · exact ⟨i,(show rel T e t (b i) by rw [hi]; exact rx).trans (none i).symm⟩
  obtain ⟨i,li⟩ := findSide u (side_leaf tree uv)
  obtain ⟨j,rj⟩ := findSide v (by
    simpa only [e,Sym2.eq_swap (a := v) (b := u)] using side_leaf tree uv.symm)
  have apart : ¬ rel T e (a i) (a j) := fun h => sep (li.trans (h.trans rj.symm))
  have ne : i ≠ j := fun h => apart (h ▸ Reachable.rfl)
  let swap := Equiv.swap i j
  let d := b ∘ swap
  have hit' : Hits a d := by
    intro x; obtain ⟨m,h | h⟩ := hits x
    · exact ⟨m,Or.inl h⟩
    · exact ⟨swap.symm m, Or.inr (by simp [d,h])⟩
  have ib : d i = b j := by simp [d,swap]
  have jb : d j = b i := by simp [d,swap]
  have subset : covered a b ⊆ covered a d := by
    intro f hf; obtain ⟨edge,m,hm⟩ := mem_covered.mp hf
    apply mem_covered.mpr; refine ⟨edge,?_⟩
    by_cases i' : m = i ∨ m = j
    · have old : ¬rel T f (a i) (b i) ∨ ¬rel T f (a j) (b j) :=
        i'.elim (fun h => Or.inl (h ▸ hm)) (fun h => Or.inr (h ▸ hm))
      rcases keep_crossing (none i) (none j) apart old with hi | hj
      · exact ⟨i,ib ▸ hi⟩
      · exact ⟨j,jb ▸ hj⟩
    · obtain ⟨mi,mj⟩ := not_or.mp i'
      exact ⟨m,by
        simpa only [d,Function.comp_apply,swap,Equiv.swap_apply_of_ne_of_ne mi mj] using hm⟩
  have inside : e ∈ covered a d := mem_covered.mpr ⟨uv,i, by
    rw [ib]; exact fun h => apart (h.trans (none j).symm)⟩
  have outside : e ∉ covered a b := fun h => by
    obtain ⟨_,n,hn⟩ := mem_covered.mp h; exact hn (none n)
  exact (Nat.not_lt_of_ge (maximal d hit')) (card_lt_card ((ssubset_iff_of_subset subset).mpr
    ⟨e,inside,outside⟩))

private theorem slots [Finite V] (tree : T.IsTree) (order : 3 ≤ Nat.card V) :
    let k := ((leaves T).ncard + 1) / 2
    ∃ a b : Fin k → leaves T, Hits a b ∧ ∀ u v, T.Adj u v → ∃ i, ¬rel T s(u,v) (a i) (b i) := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (leaves T)
  let _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,hx⟩ := tree.exists_vert_degree_one_of_nontrivial
  let _ : Nonempty (leaves T) := ⟨⟨x,degree_eq_one_iff_existsUnique_adj.mp hx⟩⟩
  let k := ((leaves T).ncard + 1) / 2
  have card : Fintype.card (leaves T) ≤ Fintype.card (Fin k × Bool) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]; dsimp [k]; omega
  obtain ⟨emb⟩ := Function.Embedding.nonempty_iff_card_le.mpr card
  let fill := Function.invFun emb
  have onto := (Function.leftInverse_invFun emb.injective).surjective
  let a (i : Fin k) := fill (i,false)
  let b (i : Fin k) := fill (i,true)
  have initial : Hits a b := by
    intro x; obtain ⟨⟨i,t⟩,ht⟩ := onto x
    cases t with
    | false => exact ⟨i, Or.inl ht⟩
    | true => exact ⟨i, Or.inr ht⟩
  let pool := univ.filter (Hits a)
  obtain ⟨d,hd,best⟩ := pool.exists_max_image (fun z => (covered a z).card)
    ⟨b,mem_filter.mpr ⟨mem_univ _,initial⟩⟩
  have hit := (mem_filter.mp hd).2
  exact ⟨a,d,hit,fun _ _ uv => cross_all tree hit
    (fun z h => best z (mem_filter.mpr ⟨mem_univ _,h⟩)) uv⟩

-- A crossing link supplies a detour for the endpoints of each deleted original edge.
-- Deleting any other edge leaves the entire original tree intact.
private theorem robust {H : SimpleGraph V} (tree : T.IsTree) (le : T ≤ H)
    (cross : ∀ u v, T.Adj u v → ∃ x y, H.Adj x y ∧ s(x, y) ≠ s(u, v) ∧ ¬rel T s(u,v) x y) :
    H.IsEdgeConnected 2 := by
  apply isEdgeConnected_two_iff_forall_not_isBridge.mpr
  refine Sym2.ind fun u v => ?_
  rw [isBridge_iff, not_not]
  by_cases uv : T.Adj u v
  · obtain ⟨x,y,xy,ne,cut⟩ := cross u v uv
    have hxy : (H.deleteEdges {s(u,v)}).Adj x y := deleteEdges_adj.mpr ⟨xy,ne⟩
    have lift := deleteEdges_mono (s := {s(u,v)}) le
    rcases sides tree u v x with ux | vx <;> rcases sides tree u v y with uy | vy
    · exact (cut (ux.symm.trans uy)).elim
    · exact (ux.mono lift).trans (hxy.reachable.trans (vy.symm.mono lift))
    · exact (uy.mono lift).trans (hxy.symm.reachable.trans (vx.symm.mono lift))
    · exact (cut (vx.symm.trans vy)).elim
  · apply (tree.connected u v).mono
    intro x y xy
    refine deleteEdges_adj.mpr ⟨le xy,?_⟩
    exact fun eq => uv ((Sym2.eq_iff.mp eq).elim (fun ⟨a,b⟩ => a ▸ b ▸ xy)
      (fun ⟨a,b⟩ => a ▸ b ▸ xy.symm))

/-- **A legal bridge augmentation by new simple edges.** Links are distinct unordered
nonloop pairs outside the original edge set. After taking their union with the base graph,
any two vertices remain connected after a single edge deletion.

Source: Marx and Végh, [§1](https://arxiv.org/pdf/1304.6593v2#page=1), for edge-connectivity
augmentation. Here every missing simple link is available and costs one. -/
def IsAugmentation (T : SimpleGraph V) (F : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ F, ¬e.IsDiag ∧ e ∉ T.edgeSet) ∧ (augmented T F).IsEdgeConnected 2

/-- **Tree-edge cut test for legal simple links.** A legal set of missing links succeeds
exactly when every tree-edge deletion separates the endpoints of at least one link.
Deletion is in the original tree when testing whether a link crosses a cut. The augmented
graph must survive deletion of any one edge, not deletion of any one vertex.

Source: Marx and Végh, [Proposition 3.4, p. 9](https://arxiv.org/pdf/1304.6593v2#page=9), for
coverage by tree paths; Verović et al., [§II, pp. 2–3](https://arxiv.org/pdf/2612.06338v1#page=3), for converting
edge-connectivity augmentation into coverage of bridge-tree edges. -/
theorem isAugmentation_iff_covers (tree : T.IsTree) {F : Finset (Sym2 V)}
    (legal : ∀ e ∈ F, ¬e.IsDiag ∧ e ∉ T.edgeSet) : IsAugmentation T F ↔
      ∀ u v, T.Adj u v → ∃ x y, s(x,y) ∈ F ∧ ¬(T.deleteEdges {s(u,v)}).Reachable x y := by
  constructor
  · intro ok u v uv; by_contra! none
    let e := s(u,v)
    have reach := isEdgeReachable_two.mp (ok.2 u v) e
    have step {x y : V} (h : ((augmented T F).deleteEdges {e}).Adj x y) : rel T e x y := by
      obtain ⟨edge, ne⟩ := deleteEdges_adj.mp h
      rcases edge with edge | edge
      · exact (show (T.deleteEdges {e}).Adj x y from deleteEdges_adj.mpr ⟨edge,ne⟩).reachable
      · exact none x y ((fromEdgeSet_adj _).mp edge).1
    have transfer {w : V} (q : Relation.ReflTransGen ((augmented T F).deleteEdges {e}).Adj u w) :
        rel T e u w := by
      induction q with
      | refl => exact .rfl
      | tail _ h ih => exact ih.trans (step h)
    have bridge : T.IsBridge s(u,v) := isAcyclic_iff_forall_isBridge.mp tree.isAcyclic uv
    exact isBridge_iff.mp bridge (transfer ((reachable_iff_reflTransGen ..).mp reach))
  · intro cut; refine ⟨legal,robust tree le_sup_left ?_⟩
    intro u v uv; obtain ⟨x,y,member,sep⟩ := cut _ _ uv
    have valid := legal s(x,y) member
    have ne : x ≠ y := fun eq => valid.1 (Sym2.mk_isDiag_iff.mpr eq)
    refine ⟨x,y,Or.inr ((fromEdgeSet_adj _).mpr ⟨member,ne⟩),?_,sep⟩
    intro eq; apply valid.2; rw [eq]; exact uv

/-- **On a tree augmentation, bridge connectivity means there are no bridges.** The
original tree guarantees connectedness, so the standard connected-after-edge-deletion
predicate agrees with the existing bridgeless predicate of the augmented graph.

Source: Marx and Végh, [§1](https://arxiv.org/pdf/1304.6593v2#page=1), for edge-connectivity
augmentation. The equivalence uses connectedness of the original graph. -/
theorem augmented_two_iff_bridgeless (tree : T.IsTree) (F : Finset (Sym2 V)) :
    (augmented T F).IsEdgeConnected 2 ↔ (augmented T F).IsBridgeless := by
  rw [isEdgeConnected_two_iff_forall_not_isBridge]
  constructor
  · exact fun h e _ => h e
  · intro h; refine Sym2.ind fun x y bridge => ?_
    have rx := (tree.connected x y).mono (show T ≤ augmented T F from le_sup_left)
    exact h _ (bridge.reachable_iff_adj.mp rx) bridge

/-- **Leaf-incidence lower bound.** A finite simple graph on at least two vertices needs
an added incidence at each degree-one vertex in any bridge augmentation. One link
can account for at most two leaves.

Source: Marx and Végh, [§3, p. 9](https://arxiv.org/pdf/1304.6593v2#page=9), explicitly
observe the `2p` bound on leaves for a tree augmented with at most `p` links. The same
incidence argument applies here to any finite simple base graph. -/
theorem leaves_le_twice_card [Finite V] [Nontrivial V] {F : Finset (Sym2 V)}
    (ok : IsAugmentation T F) : (leaves T).ncard ≤ 2 * F.card := by
  classical
  let _ := Fintype.ofFinite V
  let H := augmented T F
  have incidence {x : V} (leaf : x ∈ leaves T) : ∃ e ∈ F, x ∈ e := by
    by_contra! none
    obtain ⟨u,xu,uniq⟩ := leaf
    have unique : ∃! w, H.Adj x w := by
      refine ⟨u,Or.inl xu,?_⟩; intro w xw
      rcases xw with old | added
      · exact uniq w old
      · have link := (fromEdgeSet_adj _).mp added
        exact (none s(x,w) link.1 (Sym2.mem_mk_left ..)).elim
    have hd : H.degree x = 1 := degree_eq_one_iff_existsUnique_adj.mpr unique
    have lo := ok.2.le_degree (u := x)
    change (2 : ℕ∞) ≤ H.degree x at lo; rw [hd] at lo; norm_num at lo
  have sub : (leaves T).toFinite.toFinset ⊆ F.biUnion Sym2.toFinset := by
    intro x hx; obtain ⟨e,he,hx⟩ := incidence ((Set.Finite.mem_toFinset _).mp hx)
    exact mem_biUnion.mpr ⟨e,he,Sym2.mem_toFinset.mpr hx⟩
  calc
    (leaves T).ncard = (leaves T).toFinite.toFinset.card := Set.ncard_eq_toFinset_card _
    _ ≤ _ := (card_le_card sub).trans card_biUnion_le
    _ = 2 * F.card := by
      rw [sum_congr rfl (fun e he => Sym2.card_toFinset_of_not_isDiag e (ok.1 e he).1)]
      simp [Nat.mul_comm]

/-- **Optimal leaf-to-leaf augmentation of a tree.** For a finite simple tree on at least
three vertices there exists a legal bridge augmentation of size `⌈L/2⌉`, where `L` is
its number of leaves. Every endpoint of every added edge can be chosen among the leaves.

Source: Marx and Végh, [§3, p. 9](https://arxiv.org/pdf/1304.6593v2#page=9), for the lower
bound. The matching upper bound for unrestricted simple links is proved here by partner exchange. -/
theorem exists_leaf_augmentation [Finite V] (tree : T.IsTree) (order : 3 ≤ Nat.card V) :
    ∃ F : Finset (Sym2 V), IsAugmentation T F ∧ F.card = ((leaves T).ncard + 1) / 2 ∧
      ∀ e ∈ F, ∀ x ∈ e, x ∈ leaves T := by
  classical
  let _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let k := ((leaves T).ncard + 1) / 2
  obtain ⟨a,b,_,cross⟩ := slots tree order
  let pair (i : Fin k) := s((a i : V),(b i : V))
  let F := (univ.image pair).filter (fun e => ¬e.IsDiag)
  have legal (e) (he : e ∈ F) : ¬e.IsDiag ∧ e ∉ T.edgeSet := by
    obtain ⟨hi,diag⟩ := mem_filter.mp he
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    exact ⟨diag,leaf_nonadj tree order (a i).prop (b i).prop⟩
  have ok : IsAugmentation T F := by
    refine ⟨legal,robust tree le_sup_left ?_⟩
    intro u v uv
    obtain ⟨i,hi⟩ := cross _ _ uv
    have ne : (a i : V) ≠ (b i : V) := fun eq => hi (eq ▸ Reachable.rfl)
    have inp : pair i ∈ F := mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),
      fun diag => ne (Sym2.mk_isDiag_iff.mp diag)⟩
    exact ⟨_,_,Or.inr ((fromEdgeSet_adj _).mpr ⟨inp,ne⟩),
      fun eq => (legal _ inp).2 (by change s((a i : V),(b i : V)) ∈ T.edgeSet; rw [eq]; exact uv),
      hi⟩
  have upper : F.card ≤ k := by
    exact ((card_le_card (filter_subset _ _)).trans card_image_le).trans_eq (by simp)
  have low := leaves_le_twice_card ok
  refine ⟨F,ok, by dsimp only [k] at upper low ⊢; omega,?_⟩
  intro e he x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp he).1
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact (a i).prop
  · exact (b i).prop

/-- **Minimum number of missing edges making a tree 2-edge-connected.** In a finite simple
tree on at least three vertices, with every missing edge available at unit cost, the least
feasible number of added edges is half the leaf count rounded up. The minimum ranges over
all legal links, not only leaf-to-leaf links. The two-vertex tree has two leaves but no
missing simple edge.

Source: Marx and Végh, [§3, p. 9](https://arxiv.org/pdf/1304.6593v2#page=9), for the leaf
lower bound. The attained unrestricted cardinality formula is proved here. -/
theorem isLeast_augmentation_card [Finite V] (tree : T.IsTree) (order : 3 ≤ Nat.card V) :
    IsLeast {n : ℕ | ∃ F : Finset (Sym2 V), IsAugmentation T F ∧ F.card = n}
      (((leaves T).ncard + 1) / 2) := by
  let _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨F,ok,sz,_⟩ := exists_leaf_augmentation tree order
  refine ⟨⟨F,ok,sz⟩,?_⟩
  rintro _ ⟨R,hr,rfl⟩; have := leaves_le_twice_card hr; omega

end SimpleGraph.TreeAugmentation
