/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.GraphicMatroid
public import CSLibExt.Algorithms.Lean.Greedy.MatroidGreedyNonneg
import MathlibExt.Combinatorics.SimpleGraph.Lattice.CycleRank

/-!
# Minimum-cost multiway cut on a tree

Keep edges from most to least expensive, provided no two distinct terminals become
connected. For a tree this is the greedy algorithm of the graphic matroid obtained by
identifying the terminals. The ground elements remain the original unordered edges:
parallel images after identification are not deduplicated and loops cannot be kept.
The deleted edges form a minimum-cost cut when the graph is a tree, every edge cost is
nonnegative and the edge list is complete.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.TreeMultiwayCut

open Finset SimpleGraph
open Cslib.Algorithms.Lean.GraphicMatroid (chosen chosen_adj)
open Cslib.Algorithms.Lean.TimeM

variable {V : Type*}

/-- **Terminal separation by retained edges.** Two different terminals must not be
reachable from one another in the graph formed by the retained original edges. The
empty and one-terminal cases impose no separation constraints.

Source: Darling, Harris, Phulara and Proos, [§8.3–4, pp. 45–46](https://arxiv.org/pdf/1809.08723v1#page=45),
for forests with at most one terminal in each component. -/
def Separated (T : Finset V) (S : Set (Sym2 V)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, (fromEdgeSet S).Reachable a b → a = b

private lemma sep_mono {T : Finset V} {I J : Set (Sym2 V)} (h : Separated T J) (sub : I ⊆ J) :
    Separated T I := fun a ha b hb reach => h a ha b hb (reach.mono (fromEdgeSet_mono sub))

private lemma sep_empty (T : Finset V) : Separated T ∅ := by simp [Separated,reachable_bot]

private def cliqueT (T : Finset V) : SimpleGraph V := fromRel (fun a b => a ∈ T ∧ b ∈ T)
private def joined (T : Finset V) (S : Set (Sym2 V)) := fromEdgeSet S ⊔ cliqueT T
private def marked (H : SimpleGraph V) (T : Finset V) (x : V) := ∃ a ∈ T, H.Reachable x a

private lemma link {T : Finset V} {a b : V} (ha : a ∈ T) (hb : b ∈ T) :
    (cliqueT T).Reachable a b := by
  by_cases eq : a = b
  · exact eq ▸ Reachable.rfl
  · exact Adj.reachable ((fromRel_adj ..).mpr ⟨eq,Or.inl ⟨ha,hb⟩⟩)

private lemma joined_reach (T : Finset V) (S : Set (Sym2 V)) (a b : V) :
    (joined T S).Reachable a b ↔ (fromEdgeSet S).Reachable a b ∨
      (marked (fromEdgeSet S) T a ∧ marked (fromEdgeSet S) T b) := by
  constructor
  · rintro ⟨walk⟩; induction walk with
    | nil => exact Or.inl Reachable.rfl
    | @cons x y z edge _ ih =>
      rcases (sup_adj ..).mp edge with base | term
      · rcases ih with yz | ⟨⟨s,hs,ys⟩,mz⟩
        · exact Or.inl (base.reachable.trans yz)
        · exact Or.inr ⟨⟨s,hs,base.reachable.trans ys⟩,mz⟩
      · have xy : x ∈ T ∧ y ∈ T := by
          rcases ((fromRel_adj ..).mp term).2 with h | h
          · exact h
          · exact h.symm
        rcases ih with yz | ⟨_,mz⟩
        · exact Or.inr ⟨⟨x,xy.1,Reachable.rfl⟩,⟨y,xy.2,yz.symm⟩⟩
        · exact Or.inr ⟨⟨x,xy.1,Reachable.rfl⟩,mz⟩
  · rintro (reach | ⟨⟨s,hs,xs⟩,⟨t,ht,yt⟩⟩)
    · exact reach.mono le_sup_left
    · apply (xs.mono le_sup_left).trans
      exact ((link hs ht).mono le_sup_right).trans (yt.symm.mono le_sup_left)

private lemma graph_insert (S : Set (Sym2 V)) (a b : V) :
    fromEdgeSet (insert s(a, b) S) = fromEdgeSet S ⊔ edge a b := by
  ext x y; simp only [fromEdgeSet_adj,Set.mem_insert_iff,sup_adj,edge_adj,Sym2.eq_iff]; tauto

private lemma join_insert (T : Finset V) (S : Set (Sym2 V)) (a b : V) :
    joined T (insert s(a, b) S) = joined T S ⊔ edge a b := by
  rw [joined,joined,graph_insert]; ac_rfl

private lemma unused_edge {G : SimpleGraph V} (forest : G.IsAcyclic) {I : Set (Sym2 V)}
    (sub : I ⊆ G.edgeSet) {a b : V} (adj : G.Adj a b) (out : s(a, b) ∉ I) :
    ¬ (fromEdgeSet I).Reachable a b := by
  have br := isAcyclic_iff_forall_adj_isBridge.mp forest adj
  apply mt (fun h => Reachable.mono (G' := G.deleteEdges {s(a, b)}) ?_ h) (isBridge_iff.mp br)
  intro x y xy; obtain ⟨mem,ne⟩ := (fromEdgeSet_adj _).mp xy
  exact deleteEdges_adj.mpr ⟨sub mem,fun same => out (same ▸ mem)⟩

private lemma insert_iff {T : Finset V} {S : Set (Sym2 V)} {a b : V} (sep : Separated T S)
    (apart : ¬ (fromEdgeSet S).Reachable a b) :
    Separated T (insert s(a, b) S) ↔ ¬ (joined T S).Reachable a b := by
  rw [joined_reach,or_iff_right apart]
  constructor
  · rintro ok ⟨⟨s,hs,xs⟩,⟨t,ht,yt⟩⟩
    have path : (fromEdgeSet (insert s(a, b) S)).Reachable s t := by
      rw [graph_insert,StatMech.Lattice.reachable_sup_edge]; exact Or.inr (Or.inl ⟨xs.symm,yt⟩)
    obtain rfl := ok s hs t ht path; exact apart (xs.trans yt.symm)
  · intro good x hx y hy path
    rw [graph_insert,StatMech.Lattice.reachable_sup_edge] at path
    rcases path with base | ⟨xa,by'⟩ | ⟨xb,ay⟩
    · exact sep _ hx _ hy base
    · exact (good ⟨⟨x,hx,xa.symm⟩,⟨y,hy,by'⟩⟩).elim
    · exact (good ⟨⟨y,hy,ay⟩,⟨x,hx,xb.symm⟩⟩).elim

/-- **Greedy retention test on a forest.** For a new tree edge, the two ordinary
components are distinct. Keep it exactly when at least one endpoint's component has
no terminal. This includes a direct edge between two terminals: it must be deleted.

Source: Darling et al., [§8.4, p. 46](https://arxiv.org/pdf/1809.08723v1#page=46), for the
best-in test. Direct terminal edges and the degenerate terminal counts are included here. -/
theorem can_insert_iff {G : SimpleGraph V} (forest : G.IsAcyclic) {S : Set (Sym2 V)}
    (sub : S ⊆ G.edgeSet) {T : Finset V} (sep : Separated T S) {a b : V} (adj : G.Adj a b)
    (out : s(a, b) ∉ S) : Separated T (insert s(a, b) S) ↔
      ¬ ((∃ s ∈ T, (fromEdgeSet S).Reachable a s) ∧ (∃ t ∈ T, (fromEdgeSet S).Reachable b t)) := by
  have dis := unused_edge forest sub adj out
  rw [insert_iff sep dis,joined_reach,or_iff_right dis]; rfl

private lemma cc_order [Finite V] {A B : SimpleGraph V}
    (edges : ∀ u v, B.Adj u v → A.Reachable u v) :
    Nat.card A.ConnectedComponent ≤ Nat.card B.ConnectedComponent := by
  have paths {u v} (p : B.Walk u v) : A.Reachable u v := by
    induction p with
    | nil => exact Reachable.rfl
    | cons e _ ih => exact (edges _ _ e).trans ih
  let f : B.ConnectedComponent → A.ConnectedComponent :=
    ConnectedComponent.lift A.connectedComponentMk
    (fun _ _ p _ => ConnectedComponent.sound (paths p))
  apply Nat.card_le_card_of_surjective f
  intro c; induction c using ConnectedComponent.ind with
  | h x => exact ⟨B.connectedComponentMk x,rfl⟩

private lemma rank_count [Finite V] {G : SimpleGraph V} (forest : G.IsAcyclic) (T : Finset V)
    (S : Finset (Sym2 V)) (sub : (S : Set (Sym2 V)) ⊆ G.edgeSet) (ok : Separated T S) :
    Nat.card (joined T S).ConnectedComponent + S.card =
      Nat.card (cliqueT T).ConnectedComponent := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [joined]
  | @insert e S out ih =>
    obtain ⟨a,b⟩ := e
    have small : (S : Set (Sym2 V)) ⊆ G.edgeSet := fun _ hx => sub (mem_insert_of_mem hx)
    have substep : (S : Set (Sym2 V)) ⊆ ↑(insert s(a, b) S) := fun _ hx => mem_insert_of_mem hx
    have sep := sep_mono ok substep
    have adj : G.Adj a b := sub (mem_insert_self ..)
    have dis := unused_edge forest small adj out
    have good := (insert_iff sep dis).mp (by simpa only [coe_insert] using ok)
    have step := StatMech.Lattice.card_components_sup_edge_of_not_reachable (joined T S) a b good
    have earlier := ih small sep
    rw [coe_insert,join_insert,card_insert_of_notMem out]; omega

private lemma relative_edges {G : SimpleGraph V} (forest : G.IsAcyclic) {T : Finset V}
    {A B : Set (Sym2 V)} (subA : A ⊆ G.edgeSet) (subB : B ⊆ G.edgeSet) (sep : Separated T A)
    (stuck : ∀ e ∈ B, e ∉ A → ¬ Separated T (insert e A)) :
    ∀ x y, (fromEdgeSet B).Adj x y → (joined T A).Reachable x y := by
  intro x y edge; obtain ⟨mem,ne⟩ := (fromEdgeSet_adj _).mp edge
  by_cases inside : s(x, y) ∈ A
  · have adj : (fromEdgeSet A).Adj x y := (fromEdgeSet_adj _).mpr ⟨inside,ne⟩
    exact adj.reachable.mono le_sup_left
  · have dis := unused_edge forest subA (subB mem) inside
    exact not_not.mp (fun no => stuck _ mem inside ((insert_iff sep dis).mpr no))

private lemma augment [Finite V] {G : SimpleGraph V} (forest : G.IsAcyclic) (T : Finset V)
    {I J : Set (Sym2 V)} (si : I ⊆ G.edgeSet) (sj : J ⊆ G.edgeSet)
    (iok : Separated T I) (jok : Separated T J) (lt : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ Separated T (insert e I) := by
  classical
  by_contra! stuck
  have base := relative_edges forest si sj iok stuck
  have cmp : Nat.card (joined T I).ConnectedComponent ≤ Nat.card (joined T J).ConnectedComponent :=
    cc_order (fun x y h => by
      rcases (sup_adj ..).mp h with e | e
      · exact base _ _ e
      · exact e.reachable.mono le_sup_right)
  let := Fintype.ofFinite V
  have f (S : Set (Sym2 V)) (sub : S ⊆ G.edgeSet) (sep : Separated T S) :
      Nat.card (joined T S).ConnectedComponent + S.ncard =
        Nat.card (cliqueT T).ConnectedComponent := by
    rw [Set.ncard_eq_toFinset_card S]
    simpa only [Set.Finite.coe_toFinset] using rank_count forest T S.toFinite.toFinset
      (by simpa only [Set.Finite.coe_toFinset]) (by simpa only [Set.Finite.coe_toFinset])
  have h := f I si iok; have h' := f J sj jok; omega

/-- **Forest test after identifying all terminals.** Treat original edges as distinct
identities. After removing one retained edge, its endpoints must not be joined by the
remaining edges, even with free jumps between terminals. This bridge test preserves
parallel edge identities after contraction and detects an edge mapped to a loop.

Source: Darling et al., [§8.3, p. 45](https://arxiv.org/pdf/1809.08723v1#page=45), for contracting
the terminal star in the cycle matroid. The bridge test on original identities is proved here. -/
def ContractedForest (T : Finset V) (S : Set (Sym2 V)) : Prop :=
  ∀ a b, s(a, b) ∈ S →
    let H := fromEdgeSet (S \ {s(a, b)})
    ¬ (H.Reachable a b ∨ ((∃ t ∈ T, H.Reachable a t) ∧ (∃ t ∈ T, H.Reachable b t)))

private lemma without (S : Set (Sym2 V)) (e : Sym2 V) :
    fromEdgeSet (S \ {e}) = (fromEdgeSet S).deleteEdges {e} := by
  ext u v; simp only [fromEdgeSet_adj,deleteEdges_adj,Set.mem_sdiff,Set.mem_singleton_iff]; tauto

/-- **Separation on a forest is exactly contracted acyclicity.** For a subset of an
original forest, separation of every pair of terminals is equivalent to the edgewise
forest test after terminal identification. The statement allows adjacent terminals.

Source: Darling et al., [§8.3–4, pp. 45–46](https://arxiv.org/pdf/1809.08723v1#page=45), for the
terminal-separating forest matroid; this equivalence includes loops after identification. -/
theorem separated_iff_contractedForest {G : SimpleGraph V} (forest : G.IsAcyclic) {T : Finset V}
    {S : Set (Sym2 V)} (sub : S ⊆ G.edgeSet) : Separated T S ↔ ContractedForest T S := by
  constructor
  · intro sep a b mem
    have small : Separated T (S \ {s(a, b)}) := sep_mono sep Set.sdiff_subset
    have apart := unused_edge forest (Set.sdiff_subset.trans sub) (sub mem)
      (show s(a, b) ∉ S \ {s(a, b)} by simp)
    have ok : Separated T (insert s(a, b) (S \ {s(a, b)})) := by simpa [mem] using sep
    exact fun h => (insert_iff small apart).mp ok ((joined_reach ..).mpr h)
  · intro ac a ha b hb path
    obtain ⟨p,hp⟩ := path.exists_isPath
    cases p with
    | nil => rfl
    | @cons a x b ax tail =>
      have rest : (fromEdgeSet (S \ {s(a, x)})).Reachable x b := by
        rw [without,reachable_deleteEdges_iff_exists_walk]
        exact ⟨tail,(List.nodup_cons.mp hp.isTrail.edges_nodup).1⟩
      exact (ac a x ((fromEdgeSet_adj _).mp ax).1
        (Or.inr ⟨⟨a,ha,Reachable.rfl⟩,⟨b,hb,rest⟩⟩)).elim

/-- **Terminal-separating matroid on the edges of a forest.** Its ground elements are
the original edges, and its independent sets retain at most one terminal in every
component. Cardinal augmentation counts components after terminal identification:
each admissible insertion merges exactly two of those components.

Source: Darling et al., [§8.3, Proposition 8.0.1](https://arxiv.org/pdf/1809.08723v1#page=45).
The proof here counts identified components directly, without collapsing edge identities. -/
noncomputable def forestMatroid [Finite V] (G : SimpleGraph V) (acyc : G.IsAcyclic) (T : Finset V) :
    Matroid (Sym2 V) :=
  (IndepMatroid.ofFinite (Set.toFinite G.edgeSet) (fun S => S ⊆ G.edgeSet ∧ Separated T S)
    ⟨Set.empty_subset _,by simp [Separated,reachable_bot]⟩
    (fun _ _ h sub => ⟨sub.trans h.1,by exact sep_mono h.2 sub⟩)
    (fun _ _ h h' lt => by
      obtain ⟨e,he,out,sep⟩ := augment acyc T h.1 h'.1 h.2 h'.2 lt
      exact ⟨e,he,out,Set.insert_subset (h'.1 he) h.1,sep⟩)
    (fun _ h => h.1)).matroid

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Executable terminal-separation oracle.** Reject nonedges and test whether
retaining the proposed edge family connects distinct terminals. Insertions accepted
by this oracle in a tree are exactly the safe component merges of `can_insert_iff`.

Source: Darling et al., [§8.4, p. 46](https://arxiv.org/pdf/1809.08723v1#page=46). This uses
finite reachability, not a claimed constant-time union-find implementation. -/
def oracle (T : Finset V) (S : Finset (Sym2 V)) : Bool := decide
  (S ⊆ G.edgeFinset ∧ ∀ a ∈ T, ∀ b ∈ T, (chosen S).Reachable a b → a = b)

private lemma oracle_ok (acyc : G.IsAcyclic) (T : Finset V) (S : Finset (Sym2 V)) :
    oracle G T S = true ↔ (forestMatroid G acyc T).Indep S := by
  change _ ↔ (S : Set (Sym2 V)) ⊆ G.edgeSet ∧ Separated T S
  constructor
  · intro yes; obtain ⟨sub,sep⟩ := of_decide_eq_true yes
    exact ⟨fun _ he => mem_edgeFinset.mp (sub he),sep⟩
  · rintro ⟨sub,sep⟩; exact decide_eq_true ⟨fun _ he => mem_edgeFinset.mpr (sub he),sep⟩

/-- **Edge cut by descending-price retention.** Sort the given
edge list by descending price. Scan once using the separation oracle, and return the
complement of the retained edges. On a tree with nonnegative costs and a complete edge
list this is a minimum-cost cut (`solve_spec`); without these assumptions it need not have
least cost. This returns an edge set even in the presence of
zero costs and ties. The algorithm does not assume the input list is already sorted.

Source: Darling et al., [§8.4, pp. 45–46](https://arxiv.org/pdf/1809.08723v1#page=46), for
best-in greedy on terminal-separating forests. -/
def solve {W : Type*} [LinearOrder W] (T : Finset V) (w : Sym2 V → W) (order : List (Sym2 V)) :
    Finset (Sym2 V) := G.edgeFinset \ (matroidGreedy (oracle G T)
      (order.mergeSort (fun e f => decide (w f ≤ w e)))).ret

/-- **A genuine multiway edge cut.** Only original graph edges may be removed, and
in the graph after deletion no two distinct terminals are reachable from each other.
This is an edge-deletion objective, not a request to delete terminal vertices.

Source: Darling et al., [§8, pp. 43–46](https://arxiv.org/pdf/1809.08723v1#page=45), for
terminal separation. -/
def IsCut (T : Finset V) (C : Finset (Sym2 V)) : Prop :=
  C ⊆ G.edgeFinset ∧ ∀ a ∈ T, ∀ b ∈ T, (G.deleteEdges C).Reachable a b → a = b

private lemma complement_graph (C : Finset (Sym2 V)) :
    fromEdgeSet (↑(G.edgeFinset \ C) : Set (Sym2 V)) = G.deleteEdges C := by
  ext u v; simp only [fromEdgeSet_adj,SetLike.mem_coe,mem_sdiff,mem_edgeFinset,mem_edgeSet,
    deleteEdges_adj]; exact ⟨And.left,fun h => ⟨h,h.1.ne⟩⟩

private lemma cut_iff (T : Finset V) (C : Finset (Sym2 V)) :
    IsCut G T C ↔ C ⊆ G.edgeFinset ∧ Separated T (↑(G.edgeFinset \ C) : Set (Sym2 V)) := by
  simp only [Separated,IsCut,complement_graph]

private lemma cut_of_kept {T : Finset V} {K : Finset (Sym2 V)}
    (sub : K ⊆ G.edgeFinset) (sep : Separated T K) : IsCut G T (G.edgeFinset \ K) := by
  rw [cut_iff]; exact ⟨sdiff_subset,by rw [Finset.sdiff_sdiff_eq_self sub]; exact sep⟩

variable {W : Type*} [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]

private lemma scan_spec (acyc : G.IsAcyclic) (T : Finset V) (w : Sym2 V → W)
    (nonneg : ∀ e ∈ G.edgeFinset, 0 ≤ w e) {es : List (Sym2 V)}
    (all : ∀ e, e ∈ G.edgeFinset ↔ e ∈ es)
    (sorted : es.Pairwise fun a b => w b ≤ w a) :
    let M := forestMatroid G acyc T
    let K := (matroidGreedy (oracle G T) es).ret
    M.IsBase K ∧ ∀ I : Finset (Sym2 V), M.Indep I → ∑ e ∈ I, w e ≤ ∑ e ∈ K, w e :=
  matroidGreedy_optimal_of_nonneg (oracle_ok G acyc T) w
    (fun e he => nonneg e (mem_edgeFinset.mpr he))
    (fun e => mem_edgeFinset.symm.trans (all e)) sorted

private lemma sorted_scan (acyc : G.IsAcyclic) (T : Finset V) (w : Sym2 V → W)
    (nonneg : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (es : List (Sym2 V))
    (all : ∀ e, e ∈ G.edgeFinset ↔ e ∈ es) :
    let K := (matroidGreedy (oracle G T) (es.mergeSort (fun a b => decide (w b ≤ w a)))).ret
    (forestMatroid G acyc T).IsBase K ∧ ∀ I : Finset (Sym2 V), (forestMatroid G acyc T).Indep I →
      ∑ e ∈ I, w e ≤ ∑ e ∈ K, w e := by
  apply scan_spec G acyc T w nonneg
  · intro e; rw [List.mem_mergeSort]; exact all e
  · exact List.pairwise_mergeSort' ..

omit [Fintype V] [DecidableEq V] in
private lemma clique_reach (T : Finset V) (x y : V) :
    (cliqueT T).Reachable x y ↔ x = y ∨ x ∈ T ∧ y ∈ T := by
  simpa [joined,marked,reachable_bot] using joined_reach T (∅ : Set (Sym2 V)) x y

omit [DecidableEq V] in
private lemma initial_count (T : Finset V) :
    Nat.card (cliqueT T).ConnectedComponent + (T.card - 1) = Fintype.card V := by
  classical
  by_cases non : T.Nonempty
  · obtain ⟨r,hr⟩ := non
    let rest := (T.erase r)ᶜ
    let f : rest → (cliqueT T).ConnectedComponent := fun v => (cliqueT T).connectedComponentMk v
    have inj : Function.Injective f := by
      intro x y eq; apply Subtype.ext
      rcases (clique_reach T x y).mp (ConnectedComponent.exact eq) with eq | ⟨hx,hy⟩
      · exact eq
      · have a := x.property; have b := y.property
        simp only [rest,mem_compl,mem_erase,not_and] at a b
        exact (not_ne_iff.mp (fun h => a h hx)).trans (not_ne_iff.mp (fun h => b h hy)).symm
    have onto : Function.Surjective f := by
      intro c; induction c using ConnectedComponent.ind with
      | h x =>
        by_cases xt : x ∈ T
        · refine ⟨⟨r,by simp [rest]⟩,ConnectedComponent.sound (link hr xt)⟩
        · exact ⟨⟨x,by simp [rest,xt]⟩,rfl⟩
    have same := Nat.card_eq_of_bijective f ⟨inj,onto⟩
    rw [← same,Nat.card_eq_fintype_card,Fintype.card_coe]
    simp only [rest,card_compl,card_erase_of_mem hr]
    have h := card_le_univ T; omega
  · obtain rfl := not_nonempty_iff_eq_empty.mp non
    have bij : Function.Bijective (cliqueT (∅ : Finset V)).connectedComponentMk := by
      refine ⟨fun x y h => ?_,?_⟩
      · simpa only [notMem_empty,false_and,or_false] using
          (clique_reach ∅ x y).mp (ConnectedComponent.exact h)
      · intro c; induction c using ConnectedComponent.ind with | h x => exact ⟨x,rfl⟩
    simpa using (Nat.card_eq_of_bijective _ bij).symm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma base_connected [Finite V] (tree : G.IsTree) (T : Finset V) {K : Finset (Sym2 V)}
    (base : (forestMatroid G tree.isAcyclic T).IsBase K) : (joined T K).Connected := by
  classical
  obtain ⟨sub,sep⟩ : (K : Set (Sym2 V)) ⊆ G.edgeSet ∧ Separated T K := base.indep
  have stuck (e) (he : e ∈ G.edgeSet) (out : e ∉ K)
      (ok : Separated T (insert e (K : Set (Sym2 V)))) : False := by
    have ind : (forestMatroid G tree.isAcyclic T).Indep (insert e (K : Set (Sym2 V))) :=
      ⟨Set.insert_subset he sub,ok⟩
    have eq := base.eq_of_subset_indep ind (Set.subset_insert ..)
    apply out; change e ∈ (K : Set (Sym2 V)); rw [eq]; exact Set.mem_insert e _
  have edges := relative_edges tree.isAcyclic sub (Set.Subset.rfl (s := G.edgeSet)) sep stuck
  have cmp : Nat.card (joined T K).ConnectedComponent ≤ Nat.card G.ConnectedComponent := by
    apply cc_order; intro x y h; apply edges x y
    exact (fromEdgeSet_adj _).mpr ⟨h,h.ne⟩
  have one := card_connectedComponent_eq_one_iff.mpr tree.connected
  have : Nonempty V := tree.connected.nonempty
  have pos := Nat.card_pos (α := (joined T K).ConnectedComponent)
  exact card_connectedComponent_eq_one_iff.mp (by omega)

private lemma base_card (tree : G.IsTree) (T : Finset V) {K : Finset (Sym2 V)}
    (base : (forestMatroid G tree.isAcyclic T).IsBase K) :
    (G.edgeFinset \ K).card = T.card - 1 := by
  obtain ⟨sub,sep⟩ : (K : Set (Sym2 V)) ⊆ G.edgeSet ∧ Separated T K := base.indep
  have h := rank_count tree.isAcyclic T K sub sep
  have conn := card_connectedComponent_eq_one_iff.mpr (base_connected G tree T base)
  have ground := tree.card_edgeFinset
  have init := initial_count T
  rw [card_sdiff_of_subset (fun _ he => mem_edgeFinset.mpr (sub he))]; omega

/-- **Correctness of minimum multiway cut on a weighted tree.** For nonnegative costs
and a list containing exactly the tree's edges, `solve` returns actual original edges whose deletion
separates the terminals, has least cost over all separating deletions, and removes exactly `|T|−1`
edges (zero for no terminals). This count is for this witness, not every optimum when some edges
cost zero.

Source: Darling et al., [§8.3–4, pp. 45–46](https://arxiv.org/pdf/1809.08723v1#page=45), for the
maximum-weight terminal-separating forest. The exact deletion count and boundary cases are
proved here for trees, including adjacent terminals and nonnegative costs. -/
theorem solve_spec [AddLeftReflectLE W] (tree : G.IsTree) (T : Finset V) (w : Sym2 V → W)
    (nonneg : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (order : List (Sym2 V))
    (complete : ∀ e, e ∈ G.edgeFinset ↔ e ∈ order) :
    let C := solve G T w order
    IsCut G T C ∧ C.card = T.card - 1 ∧
      IsLeast {z | ∃ A : Finset (Sym2 V), IsCut G T A ∧ ∑ e ∈ A, w e = z} (∑ e ∈ C, w e) := by
  let K := (matroidGreedy (oracle G T) (order.mergeSort (fun a b => decide (w b ≤ w a)))).ret
  obtain ⟨base,optimal⟩ := sorted_scan G tree.isAcyclic T w nonneg order complete
  have ind : (forestMatroid G tree.isAcyclic T).Indep K := base.indep
  obtain ⟨sub,sep⟩ : (K : Set (Sym2 V)) ⊆ G.edgeSet ∧ Separated T K := ind
  have included : K ⊆ G.edgeFinset := fun _ hx => mem_edgeFinset.mpr (sub hx)
  have cut := cut_of_kept G included sep
  refine ⟨cut,base_card G tree T base,⟨_,cut,rfl⟩,?_⟩
  rintro _ ⟨A,ok,rfl⟩
  have feasible := (cut_iff G T A).mp ok
  have alt : (forestMatroid G tree.isAcyclic T).Indep (↑(G.edgeFinset \ A) : Set (Sym2 V)) :=
    ⟨fun _ h => mem_edgeFinset.mp (mem_sdiff.mp h).1,feasible.2⟩
  have bound := optimal (G.edgeFinset \ A) alt
  have total₁ := sum_sdiff (f := w) included
  have total₂ := sum_sdiff (f := w) feasible.1
  change ∑ e ∈ G.edgeFinset \ K, w e ≤ ∑ e ∈ A, w e
  apply le_of_add_le_add_left (a := ∑ e ∈ G.edgeFinset \ A, w e)
  calc (∑ e ∈ G.edgeFinset \ A, w e) + (∑ e ∈ G.edgeFinset \ K, w e) ≤
        (∑ e ∈ K, w e) + ∑ e ∈ G.edgeFinset \ K, w e := add_le_add_left bound _
       _ = _ := by rw [add_comm, total₁, total₂]

/-- **Each retained component is rooted at exactly one terminal.** On a tree
with nonnegative costs and a complete edge list, when terminals
exist, none of the greedy result's components is left unassigned: every vertex can
reach a unique terminal without crossing a deleted edge. This gives the components a
terminal labeling, not merely the right number of cut edges.

Source: Darling et al., [§8.4, p. 46](https://arxiv.org/pdf/1809.08723v1#page=46), for the
best-in terminal-separating forest. The component-label conclusion is proved here. -/
theorem unique_terminal (tree : G.IsTree) (T : Finset V) (non : T.Nonempty)
    (w : Sym2 V → W) (nonneg : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (order : List (Sym2 V))
    (complete : ∀ e, e ∈ G.edgeFinset ↔ e ∈ order) (v : V) :
    ∃! t, t ∈ T ∧ (G.deleteEdges (solve G T w order)).Reachable v t := by
  let K := (matroidGreedy (oracle G T) (order.mergeSort (fun a b => decide (w b ≤ w a)))).ret
  obtain ⟨base,_⟩ := sorted_scan G tree.isAcyclic T w nonneg order complete
  have conn : (joined T K).Connected := base_connected G tree T base
  obtain ⟨sub,sep⟩ : (K : Set (Sym2 V)) ⊆ G.edgeSet ∧ Separated T K := base.indep
  have incl : K ⊆ G.edgeFinset := fun _ he => mem_edgeFinset.mpr (sub he)
  have eq : G.deleteEdges (solve G T w order) = fromEdgeSet (↑K : Set (Sym2 V)) := by
    rw [← complement_graph]
    change fromEdgeSet (↑(G.edgeFinset \ (G.edgeFinset \ K)) : Set (Sym2 V)) = _
    rw [Finset.sdiff_sdiff_eq_self incl]
  rw [eq]; obtain ⟨s,hs⟩ := non
  have one : marked (fromEdgeSet (↑K : Set (Sym2 V))) T v := by
    rcases (joined_reach T K v s).mp (conn.preconnected v s) with vs | ⟨hv,_⟩
    · exact ⟨s,hs,vs⟩
    · exact hv
  obtain ⟨t,ht,vt⟩ := one
  exact ⟨t,⟨ht,vt⟩,fun x ⟨hx,vx⟩ => sep _ hx _ ht (vx.symm.trans vt)⟩

omit [DecidableEq V] in
/-- **Edge cuts and terminal labelings describe the same feasible deletions.** A set
of original edges is a cut iff there is a labeling that fixes the terminals and is
constant across every uncut edge. For a nonempty terminal set the labels can all be
chosen from it. An edge in the supplied cut may still have equal labels at its ends.

Source: Darling et al., [§8](https://arxiv.org/pdf/1809.08723v1#page=45), for the terminal
partition model. This graph-level bridge to the label formulation is proved here. -/
theorem cut_iff_label (T : Finset V) (C : Finset (Sym2 V)) : IsCut G T C ↔
    C ⊆ G.edgeFinset ∧ ∃ f : V → V, (∀ t ∈ T, f t = t) ∧
      (T.Nonempty → ∀ x, f x ∈ T) ∧ ∀ u v, G.Adj u v → s(u, v) ∉ C → f u = f v := by
  constructor
  · rintro ⟨sub,sep⟩
    classical
    let H := G.deleteEdges (C : Set (Sym2 V))
    let lab (c : H.ConnectedComponent) : V :=
      if h : ∃ t ∈ T, H.connectedComponentMk t = c then h.choose
      else if h : T.Nonempty then h.choose else Quot.out c
    refine ⟨sub,fun x => lab (H.connectedComponentMk x),?_,?_,?_⟩
    · intro t ht
      have ex : ∃ s ∈ T, H.connectedComponentMk s = H.connectedComponentMk t := ⟨t,ht,rfl⟩
      simp only [lab,dite_eq_left ex]
      exact sep _ ex.choose_spec.1 _ ht (ConnectedComponent.exact ex.choose_spec.2)
    · intro non x; dsimp only [lab]; split <;> rename_i h
      · exact h.choose_spec.1
      · simpa only [dite_eq_left non] using non.choose_spec
    · intro u v adj keep; exact congrArg lab (ConnectedComponent.sound
        (Adj.reachable (G := H) (deleteEdges_adj.mpr ⟨adj,keep⟩)))
  · rintro ⟨sub,f,fix,_,agree⟩
    have walk {x y} (p : (G.deleteEdges (C : Set (Sym2 V))).Walk x y) : f x = f y := by
      induction p with
      | nil => rfl
      | cons adj _ ih =>
        exact (agree _ _ (deleteEdges_adj.mp adj).1 (deleteEdges_adj.mp adj).2).trans ih
    exact ⟨sub,fun x hx y hy ⟨p⟩ => (fix x hx).symm.trans ((walk p).trans (fix y hy))⟩

omit [DecidableEq V] in
/-- **The unit-cost decision threshold on a tree.** Deleting at most `k` edges
separates all terminals exactly when `|T|−1 ≤ k`, with truncated subtraction at zero.
This is the graph-level tree specialization, not a complexity classification for
the general bitstring-encoded multiway cut language.

Source: Darling et al., [§8.4, p. 46](https://arxiv.org/pdf/1809.08723v1#page=46), for greedy
terminal forests. The exact unit-cost threshold is proved here. -/
theorem exists_cut_card_le_iff (tree : G.IsTree) (T : Finset V) (k : ℕ) :
    (∃ C : Finset (Sym2 V), IsCut G T C ∧ C.card ≤ k) ↔ T.card - 1 ≤ k := by
  classical
  let es := G.edgeFinset.toList
  obtain ⟨ok,size,least⟩ := solve_spec G tree T (fun _ => (1 : ℕ)) (by simp) es (by simp [es])
  constructor
  · rintro ⟨C,hc,hk⟩
    have le := least.2 (show (∑ _e ∈ C, (1 : ℕ)) ∈ _ from ⟨C,hc,rfl⟩)
    simp only [sum_const,smul_eq_mul,mul_one] at le; exact size ▸ le.trans hk
  · intro hk; exact ⟨_,ok,size.trans_le hk⟩

end Cslib.Algorithms.Lean.TreeMultiwayCut
