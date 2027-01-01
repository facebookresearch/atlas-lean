/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.StableXSets.Paths
public import Domains.Biology.Phylogenetics.ConsensusMonotonicity

/-!
# Displayed trees and support trees from leaf selections

A subdivision is recorded by its paths from the branching root to the labelled leaves. Their
union has exactly one path from that root to each visited vertex. Its clusters are indexed by
visited tree vertices: the other vertices have just one child, so add no cluster. In the
unfolding one must instead index clusters by path prefixes, since different copies of a
vertex can have different sets of selected descendants.

## References

* Katharina T. Huber and Guillaume E. Scholz, "Phylogenetic networks that are their own
  fold-ups", arXiv (2018), Section 3 (Lemma 3.1), Section 4 (Lemma 4.1, Theorem 4.2) and
  Section 5 (Theorem 5.1), <https://doi.org/10.48550/arXiv.1804.01841>
  Published version: Advances in Applied Mathematics 113 (2020) 101959,
  <https://doi.org/10.1016/j.aam.2019.101959> (not read; unverified).
-/

@[expose] public section

namespace StablePhylogenetics.Network

open Domains.Biology.Phylogenetics.ConsensusMonotonicity (Hierarchy)
open Relation (ReflTransGen)

variable {V X : Type*} {N : Network V X}

private theorem port_reaches_tree (h : N.IsPhylogenetic) (v : V) (z : Option (N.stack v)) :
    ReflTransGen N.Adj (N.portVertex ⟨v, z⟩) (.inl v) := by
  have finalPort : ReflTransGen N.Adj (N.portVertex ⟨v, none⟩) (.inl v) := by
    by_cases ht : N.HasTerminal v
    · simp only [portVertex, ht, dite_true]
      exact .single rfl
    · simp only [portVertex, ht, dite_false]
      exact .refl
  cases z with
  | none => exact finalPort
  | some a =>
    induction a using (h.terminates v).induction with
    | h a ih =>
      refine ReflTransGen.head (b := N.portVertex ⟨v, N.down v a⟩) rfl ?_
      cases e : N.down v a with
      | none => exact finalPort
      | some b => exact ih b e

/-- The reduced graph's rootedness lifts to the actual graph: each reduced arc enters a
port, then follows a finite chain of hybrids to the next tree vertex. -/
theorem IsPhylogenetic.reaches_tree (h : N.IsPhylogenetic) (v : V) :
    ReflTransGen N.Adj (.inl N.root) (.inl v) := by
  classical
  induction h.rooted v with
  | refl => exact .refl
  | @tail u t _ edge ih =>
    have i : Fin (multiplicity N.dag u t) := ⟨0, Multiset.count_pos.mpr edge⟩
    exact ih.trans (.head ((N.adj_port_iff u t _).mpr ⟨i, rfl⟩)
      (port_reaches_tree h t (N.entry u t i)))

/-- Add one common path above the branching root. This construction does not require
stability, and keeps every chosen arc below the branching root. -/
theorem Fan.extend (F : N.Fan) (h : N.IsPhylogenetic) : ∃ C : N.XSet, C.fan = F := by
  obtain ⟨p, hp, chain, first, last⟩ :=
    List.exists_isChain_ne_nil_of_relationReflTransGen (h.reaches_tree F.top)
  have he : p.dropLast ++ [(Sum.inl F.top : N.Vertex)] = p := by
    rw [← last, List.dropLast_append_getLast hp]
  exact ⟨⟨F, p.dropLast, by rw [he, List.head?_eq_some_head hp, first], by rwa [he]⟩, rfl⟩

/-- The selected leaf copy of each taxon is a directed path from the network root to
its labelled vertex, with the prescribed path below the common branching point. -/
theorem XSet.root_path (C : N.XSet) (x : X) :
    let p := C.stem ++ C.fan.route x
    p.head? = some (.inl N.root) ∧ p.IsChain N.Adj ∧
      ∃ t, p.getLast? = some (.inl t) ∧ N.dag.label t = some x := by
  obtain ⟨l, e⟩ := List.head?_eq_some_iff.mp (C.fan.start x)
  have hc := C.fan.chain x
  rw [e] at hc
  refine ⟨?_, ?_, ?_⟩
  · cases he : C.stem <;> simpa [he, e] using C.start
  · have h := C.chain.append_overlap (l₃ := l) hc (by simp)
    simpa [e] using h
  · rw [List.getLast?_append_of_ne_nil _ (by simp [e])]
    exact C.fan.finish x

/-- The path from the common branching point to an occurrence, including both ends. -/
def Fan.prefixPath {F : N.Fan} (a : F.Occurrence) : List N.Vertex :=
  a.val.1 ++ [Sum.inl a.val.2]

variable [Fintype X]

/-- The path union is a subdivision of `T`: each visited vertex has a unique history, and
its tree vertices give exactly the clusters of `T` after suppressing unary chains. -/
def Fan.Subdivision (F : N.Fan) (T : Hierarchy X) : Prop :=
  F.Embedded ∧ ∀ A, A ∈ T.val ↔ ∃ t : V, (∃ x, (.inl t : N.Vertex) ∈ F.route x) ∧
    ∀ x, x ∈ A ↔ (.inl t : N.Vertex) ∈ F.route x

/-- Some subgraph of the network is a subdivision with the prescribed labelled tree. -/
def Displays (N : Network V X) (T : Hierarchy X) : Prop := ∃ F : N.Fan, F.Subdivision T

/-- A subdivision of `T` is a spanning tree of the expanded network. -/
def IsBaseTree (N : Network V X) (T : Hierarchy X) : Prop :=
  ∃ F : N.Fan, F.Subdivision T ∧ F.Spanning

/-- Suppress unary vertices of the selected subtree in the unfolding by retaining just
its distinct clusters. The selected leaves below an occurrence are determined by a prefix,
not merely by the final vertex of that prefix. -/
def XSet.Endorses (C : N.XSet) (T : Hierarchy X) : Prop :=
  ∀ A, A ∈ T.val ↔ ∃ a : C.fan.Occurrence, ∀ x, x ∈ A ↔ Fan.prefixPath a <+: C.fan.route x

omit [Fintype X] in
private theorem route_prefix_iff (F : N.Fan) (h : N.IsPhylogenetic) (x y : X) :
    F.route x <+: F.route y ↔ y = x := by
  classical
  refine ⟨?_, fun e ↦ e ▸ List.prefix_refl _⟩
  rintro ⟨l, e⟩
  obtain ⟨t, hx, ht⟩ := F.finish x
  cases l with
  | nil =>
    obtain ⟨s, hy, hs⟩ := F.finish y
    rw [← e, List.append_nil, hx] at hy
    have eq := Sum.inl.inj (Option.some.inj hy)
    subst s
    exact Option.some.inj (hs.symm.trans ht)
  | cons a l =>
    have hc := F.chain y
    rw [← e] at hc
    have ha := (List.isChain_append.mp hc).2.2 (.inl t) hx a rfl
    obtain ⟨v, i, _⟩ := ha
    have hv : v ∈ N.dag.next t := Multiset.count_pos.mp (Nat.zero_lt_of_lt i.isLt)
    have hnone := (h.interior t).mpr (by intro hzero; simp [hzero] at hv)
    simp [ht] at hnone

/-- Every selection endorses a rooted taxon tree. The full paths give the singletons,
and any two prefixes leading to the same selected leaf are comparable. -/
theorem XSet.exists_endorsed (C : N.XSet) (h : N.IsPhylogenetic) :
    ∃ T : Hierarchy X, C.Endorses T := by
  classical
  let F := C.fan
  let H := (Finset.univ : Finset (Finset X)).filter fun A ↦
    ∃ a : F.Occurrence, ∀ x, x ∈ A ↔ Fan.prefixPath a <+: F.route x
  have mem (A : Finset X) : A ∈ H ↔
      ∃ a : F.Occurrence, ∀ x, x ∈ A ↔ Fan.prefixPath a <+: F.route x := by simp [H]
  refine ⟨⟨H, ?_⟩, mem⟩
  refine ⟨(mem _).mpr ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, _⟩ := F.fork
    obtain ⟨l, hx⟩ := List.head?_eq_some_iff.mp (F.start x)
    refine ⟨⟨([], F.top), x, l, hx⟩, fun y ↦ ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ _⟩⟩
    obtain ⟨r, hr⟩ := List.head?_eq_some_iff.mp (F.start y)
    exact ⟨r, hr.symm⟩
  · intro A hA
    obtain ⟨a, ha⟩ := (mem A).mp hA
    obtain ⟨x, l, e⟩ := a.property
    exact ⟨⟨x, (ha x).mpr ⟨l, by simp [Fan.prefixPath, e]⟩⟩, Finset.subset_univ _⟩
  · intro x _
    obtain ⟨t, hx, _⟩ := F.finish x
    have e := List.dropLast_append_getLast? _ hx
    let a : F.Occurrence := ⟨((F.route x).dropLast, t), x, [], e.symm⟩
    refine (mem _).mpr ⟨a, fun y ↦ ?_⟩
    rw [show Fan.prefixPath a = F.route x from e, route_prefix_iff F h, Finset.mem_singleton]
  · intro A hA B hB
    obtain ⟨a, ha⟩ := (mem A).mp hA
    obtain ⟨b, hb⟩ := (mem B).mp hB
    by_cases hd : Disjoint A B
    · exact .inr (.inr hd)
    obtain ⟨x, hx, hy⟩ := Finset.not_disjoint_iff.mp hd
    have ea := (ha x).mp hx
    have eb := (hb x).mp hy
    rcases le_total (Fan.prefixPath a).length (Fan.prefixPath b).length with hab | hba
    · obtain ⟨l, e⟩ := eb
      rw [← e] at ea
      have hp := (List.isPrefix_append_of_length hab).mp ea
      exact .inr (.inl fun y hby ↦ (ha y).mpr (hp.trans ((hb y).mp hby)))
    · obtain ⟨l, e⟩ := ea
      rw [← e] at eb
      have hp := (List.isPrefix_append_of_length hba).mp eb
      exact .inl fun y hay ↦ (hb y).mpr (hp.trans ((ha y).mp hay))

omit [Fintype X] in
private theorem below_iff_visited {F : N.Fan} (he : F.Embedded) (a : F.Occurrence) (x : X) :
    Fan.prefixPath a <+: F.route x ↔ (.inl a.val.2 : N.Vertex) ∈ F.route x := by
  constructor
  · rintro ⟨l, hl⟩
    rw [← hl]
    simp [Fan.prefixPath]
  · intro hv
    obtain ⟨u, l, hu⟩ := List.mem_iff_append.mp hv
    have eq := he _ u _ a.property ⟨x, l, hu⟩
    exact ⟨l, by simp [Fan.prefixPath, eq, hu]⟩

/-- In an embedded family, grouping leaves by their path prefixes or by the vertices
visited gives the same clusters. -/
theorem XSet.subdivision_iff (C : N.XSet) (T : Hierarchy X) :
    C.fan.Subdivision T ↔ C.fan.Embedded ∧ C.Endorses T := by
  refine and_congr_right fun he ↦ forall_congr' fun A ↦ iff_congr Iff.rfl ?_
  constructor
  · rintro ⟨t, ⟨x, hx⟩, eq⟩
    obtain ⟨u, l, hu⟩ := List.mem_iff_append.mp hx
    let a : C.fan.Occurrence := ⟨(u, t), x, l, hu⟩
    exact ⟨a, fun y ↦ (eq y).trans (below_iff_visited he a y).symm⟩
  · rintro ⟨a, eq⟩
    obtain ⟨x, l, hx⟩ := a.property
    exact ⟨a.val.2, ⟨x, List.mem_iff_append.mpr ⟨_, l, hx⟩⟩,
      fun y ↦ (eq y).trans (below_iff_visited he a y)⟩

/-- Every embedding determines an endorsement with the same paths below its root.
This holds even when the network has stacked reticulations. -/
theorem Fan.Subdivision.endorsed {F : N.Fan} {T : Hierarchy X} (hf : F.Subdivision T)
    (h : N.IsPhylogenetic) : ∃ C : N.XSet, C.fan = F ∧ C.Endorses T := by
  obtain ⟨C, rfl⟩ := F.extend h
  exact ⟨C, rfl, ((C.subdivision_iff T).mp hf).2⟩

/-- A stable network displays precisely the trees endorsed by a leaf selection whose
projection to pendant types is injective. -/
theorem displays_iff (h : N.SemiResolved) (hs : N.Stable h) (T : Hierarchy X) :
    N.Displays T ↔ ∃ C : N.XSet, C.Endorses T ∧ Function.Injective (C.fan.projection h) := by
  constructor
  · rintro ⟨F, hf⟩
    obtain ⟨C, rfl, e⟩ := hf.endorsed h.toIsPhylogenetic
    exact ⟨C, e, (C.fan.projection_injective_iff h hs).mpr hf.1⟩
  · rintro ⟨C, e, hi⟩
    exact ⟨C.fan, (C.subdivision_iff T).mpr ⟨(C.fan.projection_injective_iff h hs).mp hi, e⟩⟩

/-- For a base tree the projection must also cover every pendant type. The resulting
subdivision spans all hybrids as well as the tree vertices. -/
theorem isBaseTree_iff (h : N.SemiResolved) (hs : N.Stable h) (T : Hierarchy X) :
    N.IsBaseTree T ↔ ∃ C : N.XSet, C.Endorses T ∧ Function.Bijective (C.fan.projection h) := by
  constructor
  · rintro ⟨F, hf, span⟩
    obtain ⟨C, rfl, e⟩ := hf.endorsed h.toIsPhylogenetic
    exact ⟨C, e, (C.fan.projection_injective_iff h hs).mpr hf.1,
      (C.fan.projection_surjective_iff h hs).mpr span⟩
  · rintro ⟨C, e, hi, onto⟩
    exact ⟨C.fan, (C.subdivision_iff T).mpr ⟨(C.fan.projection_injective_iff h hs).mp hi, e⟩,
      (C.fan.projection_surjective_iff h hs).mp onto⟩

end StablePhylogenetics.Network
