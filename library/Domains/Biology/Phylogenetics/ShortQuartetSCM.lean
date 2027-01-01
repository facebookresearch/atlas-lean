/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits

/-!
# Exact recovery by the strict consensus merger

For correct restrictions of a positively weighted unrooted binary tree covering all taxa,
with a common core and pairwise disjoint private sets, coverage of every short quartet ensures
exact strict consensus merger recovery in any binary plan using each source exactly once, as
stated in `WantedExt.Biology.ShortQuartetSCMWanted.scm_exact_of_shortQuartet_coverage`.
-/

@[expose] public section

namespace WantedExt.Biology.ShortQuartetSCMWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits

/-- A closest leaf in the branch reached by traversing `u v`. Distances are sums of the
weights on paths in this very tree; all minimizers, including ties, are allowed. -/
def IsNearestLeaf {α : Type} [Fintype α] [DecidableEq α]
    (T : UnrootedBinaryTree α) (w : Sym2 T.V → ℝ) (u v : T.V) (a : α) : Prop :=
  a ∈ edgeSide T u v ∧
    ∃ p : T.G.Walk u (T.label a), p.IsPath ∧
      ∀ b ∈ edgeSide T u v, ∀ q : T.G.Walk u (T.label b), q.IsPath →
        (p.edges.map w).sum ≤ (q.edges.map w).sum

/-- Four nearest leaves in the four branches incident to an internal edge. -/
def IsShortQuartet {α : Type} [Fintype α] [DecidableEq α]
    (T : UnrootedBinaryTree α) (w : Sym2 T.V → ℝ) (a : Fin 4 → α) : Prop :=
  ∃ u v r₀ r₁ r₂ r₃ : T.V,
    T.G.Adj u v ∧ T.G.degree u = 3 ∧ T.G.degree v = 3 ∧
    T.G.Adj u r₀ ∧ T.G.Adj u r₁ ∧ r₀ ≠ v ∧ r₁ ≠ v ∧ r₀ ≠ r₁ ∧
    T.G.Adj v r₂ ∧ T.G.Adj v r₃ ∧ r₂ ≠ u ∧ r₃ ≠ u ∧ r₂ ≠ r₃ ∧
    IsNearestLeaf T w u r₀ (a 0) ∧ IsNearestLeaf T w u r₁ (a 1) ∧
    IsNearestLeaf T w v r₂ (a 2) ∧ IsNearestLeaf T w v r₃ (a 3)

/-- Restriction of a split system to `S`: intersect each side with `S`, discard empty
and full sides, and identify duplicates. Identifying duplicate splits suppresses the
vertices of degree two in the minimal subtree spanning `S`. -/
def restrictSplits {α : Type} [DecidableEq α]
    (S : Finset α) (F : Finset (Finset α)) : Finset (Finset α) :=
  (F.image (· ∩ S)).filter fun C => C.Nonempty ∧ C ≠ S

/-- Add complements relative to `S`, discarding empty and full sides. -/
def completeSides {α : Type} [DecidableEq α]
    (S : Finset α) (F : Finset (Finset α)) : Finset (Finset α) :=
  (F ∪ F.image (S \ ·)).filter fun C => C.Nonempty ∧ C ≠ S

/-- Split coordinates for a possibly unresolved intermediate tree. A complete compatible
split system specifies its topology without requiring all internal degrees to be three. -/
structure SplitTopology (α : Type) where
  taxa : Finset α
  sides : Finset (Finset α)

/-- Splits of a source tree, with its subtype labels included in the ambient taxon set. -/
noncomputable def sourceTopology {α : Type} [DecidableEq α] (S : Finset α)
    (t : UnrootedBinaryTree {a // a ∈ S}) : SplitTopology α :=
  ⟨S, (edgeSplits t).image fun C => C.image Subtype.val⟩

/-- The edges along the path that becomes the backbone edge with oriented side `D`. -/
def edgeFiber {α : Type} [DecidableEq α]
    (B : Finset α) (F : Finset (Finset α)) (D : Finset α) : Finset (Finset α) :=
  F.filter fun C => C ∩ B = D

/-- The smallest side along an oriented backbone edge. -/
def lowerSide {α : Type} [DecidableEq α]
    (S B : Finset α) (F : Finset (Finset α)) (D : Finset α) : Finset α :=
  S.filter fun x => ∀ C ∈ edgeFiber B F D, x ∈ C

/-- The largest side along an oriented backbone edge. The difference between
this side and `lowerSide` is precisely the taxa grafted along that edge. -/
def upperSide {α : Type} [DecidableEq α]
    (B : Finset α) (F : Finset (Finset α)) (D : Finset α) : Finset α :=
  (edgeFiber B F D).biUnion id

/-- Reattach grafts along one backbone edge. If both inputs have grafts, retain only the
endpoint splits: one subdivision vertex receives every graft, without resolving their order.
Otherwise preserve the subdivided path from the contributing source. -/
def mergeEdge {α : Type} [DecidableEq α]
    (L R : SplitTopology α) (B D : Finset α) : Finset (Finset α) :=
  let l₀ := lowerSide L.taxa B L.sides D
  let l₁ := upperSide B L.sides D
  let r₀ := lowerSide R.taxa B R.sides D
  let r₁ := upperSide B R.sides D
  if l₀ ≠ l₁ ∧ r₀ ≠ r₁ then
    {l₀ ∪ r₀, l₁ ∪ r₁}
  else
    ((edgeFiber B L.sides D).image (· ∪ r₀)) ∪
      ((edgeFiber B R.sides D).image (l₀ ∪ ·))

/-- Strict consensus merger in split coordinates: take the strict common backbone,
retain the hanging subtrees, and reattach them by `mergeEdge`. Pendant splits are included.
No binary refinement is chosen at a collision. -/
def scm {α : Type} [DecidableEq α] (L R : SplitTopology α) : SplitTopology α :=
  let S := L.taxa ∪ R.taxa
  let B := L.taxa ∩ R.taxa
  let backbone := restrictSplits B L.sides ∩ restrictSplits B R.sides
  let hanging := (L.sides ∪ R.sides).filter fun C => Disjoint C B
  ⟨S, completeSides S
    (S.image (fun a => {a}) ∪ hanging ∪ backbone.biUnion (mergeEdge L R B))⟩

/-- A binary plan specifies both the order of the sources and the parenthesization. -/
inductive MergePlan (ι : Type) where
  | source : ι → MergePlan ι
  | merge : MergePlan ι → MergePlan ι → MergePlan ι

/-- The multiset records every occurrence of a source in a merging plan. -/
def MergePlan.sources {ι : Type} : MergePlan ι → Multiset ι
  | .source i => {i}
  | .merge p q => p.sources + q.sources

/-- Execute a merging plan using the specified strict consensus merger. -/
noncomputable def MergePlan.run {α ι : Type} [DecidableEq α]
    (t : ι → SplitTopology α) : MergePlan ι → SplitTopology α
  | .source i => t i
  | .merge p q => scm (p.run t) (q.run t)

section Branches

open SimpleGraph
variable {α : Type} [Fintype α] [DecidableEq α] (T : UnrootedBinaryTree α)

omit [DecidableEq α] in
private theorem mem_side {u v : T.V} {x : α} :
    x ∈ edgeSide T u v ↔ T.G.dist (T.label x) v < T.G.dist (T.label x) u := by
  simp [edgeSide]

private noncomputable def treePath (u v : T.V) : T.G.Walk u v :=
  (T.isTree.connected.exists_path_of_dist u v).choose

omit [Fintype α] [DecidableEq α] in
private theorem treePath_spec (u v : T.V) :
    (treePath T u v).IsPath ∧ (treePath T u v).length = T.G.dist u v :=
  (T.isTree.connected.exists_path_of_dist u v).choose_spec

omit [Fintype α] [DecidableEq α] in
private theorem path_eq {u v : T.V} {p q : T.G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) : p = q :=
  congrArg Subtype.val ((T.isTree.isAcyclic.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq⟩)

omit [Fintype α] [DecidableEq α] in
private theorem treePath_step {u v z : T.V} (h : T.G.Adj u v)
    (hz : T.G.dist z v < T.G.dist z u) :
    treePath T u z = .cons h (treePath T v z) := by
  classical
  apply path_eq T (treePath_spec T u z).1
  apply (treePath_spec T v z).1.cons
  intro hm
  let p := treePath T v z
  change u ∈ p.support at hm
  have hdecomp := congrArg Walk.length (p.take_spec hm)
  rw [Walk.length_append] at hdecomp
  have htail := dist_le (p.dropUntil u hm)
  have hlen : p.length = T.G.dist v z := (treePath_spec T v z).2
  rw [dist_comm (u := v) (v := z)] at hlen
  rw [dist_comm (u := u) (v := z)] at htail
  omega

omit [Fintype α] [DecidableEq α] in
private theorem next_unique {u v v' z : T.V} (hv : T.G.Adj u v) (hv' : T.G.Adj u v')
    (h : T.G.dist z v < T.G.dist z u) (h' : T.G.dist z v' < T.G.dist z u) : v = v' := by
  have he := (treePath_step T hv h).symm.trans (treePath_step T hv' h')
  have hs := congrArg (fun p : T.G.Walk u z => p.support.tail.head?) he
  have head {x y : T.V} (p : T.G.Walk x y) : p.support.head? = some x := by
    cases p <;> rfl
  simpa only [Walk.support_cons, List.tail_cons, head, Option.some.injEq] using hs

omit [DecidableEq α] in
private theorem side_disjoint {u v r : T.V} (hv : T.G.Adj u v) (hr : T.G.Adj u r)
    (hne : v ≠ r) : Disjoint (edgeSide T u v) (edgeSide T u r) := by
  rw [Finset.disjoint_left]
  intro x hxv hxr
  exact hne (next_unique T hv hr ((mem_side T).mp hxv) ((mem_side T).mp hxr))

omit [Fintype α] [DecidableEq α] in
private theorem neighbors_three {v p : T.V} (hv : T.G.degree v = 3) (hp : T.G.Adj v p) :
    ∃ l r, T.G.Adj v l ∧ T.G.Adj v r ∧ l ≠ p ∧ r ≠ p ∧ l ≠ r ∧
      ∀ q, T.G.Adj v q → q = p ∨ q = l ∨ q = r := by
  classical
  have hpm := (T.G.mem_neighborFinset v p).mpr hp
  have hc : ((T.G.neighborFinset v).erase p).card = 2 := by
    rw [Finset.card_erase_of_mem hpm, SimpleGraph.card_neighborFinset_eq_degree, hv]
  obtain ⟨l, r, hlr, he⟩ := Finset.card_eq_two.mp hc
  have hl : l ∈ (T.G.neighborFinset v).erase p := by rw [he]; simp
  have hr : r ∈ (T.G.neighborFinset v).erase p := by rw [he]; simp
  simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hl hr
  refine ⟨l, r, hl.2, hr.2, hl.1, hr.1, hlr, fun q hq => ?_⟩
  by_cases hqp : q = p
  · exact Or.inl hqp
  · right
    have hm : q ∈ (T.G.neighborFinset v).erase p := by simpa using And.intro hqp hq
    simpa [he] using hm

private theorem side_partition {p v l r : T.V} (hp : T.G.Adj v p)
    (hl : T.G.Adj v l) (hr : T.G.Adj v r) (hlp : l ≠ p) (hrp : r ≠ p)
    (hdeg : T.G.degree v = 3)
    (hneighbors : ∀ q, T.G.Adj v q → q = p ∨ q = l ∨ q = r) :
    edgeSide T p v = edgeSide T v l ∪ edgeSide T v r := by
  ext x
  rw [← compl_edgeSide T hp, Finset.mem_compl, Finset.mem_union]
  constructor
  · intro hx
    have hn : v ≠ (T.label x : T.V) := by
      intro he
      rw [he, (T.label x).2] at hdeg
      omega
    obtain ⟨q, hq, hd⟩ := SimpleGraph.exists_parent T.isTree.connected hn
    have hmem : x ∈ edgeSide T v q := (mem_side T).mpr (by omega)
    rcases hneighbors q hq with rfl | rfl | rfl
    · exact (hx hmem).elim
    · exact Or.inl hmem
    · exact Or.inr hmem
  · rintro (hx | hx) hp'
    · exact Finset.disjoint_left.mp (side_disjoint T hl hp hlp) hx hp'
    · exact Finset.disjoint_left.mp (side_disjoint T hr hp hrp) hx hp'

omit [Fintype α] [DecidableEq α] in
private theorem label_vertex {v : T.V} (hv : T.G.degree v = 1) :
    ∃ x : α, (T.label x : T.V) = v :=
  ⟨T.label.symm ⟨v, hv⟩, congrArg Subtype.val (T.label.apply_symm_apply ⟨v, hv⟩)⟩

omit [DecidableEq α] in
private theorem side_leaf {p v : T.V} (hp : T.G.Adj v p) {a : α}
    (ha : (T.label a : T.V) = v) : edgeSide T p v = {a} := by
  have hdeg := (T.label a).2
  rw [ha, ← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg
  obtain ⟨q, hq⟩ := hdeg
  have huniq (r : T.V) (hr : T.G.Adj v r) : r = p := by
    have hm := (T.G.mem_neighborFinset v r).mpr hr
    have hpm := (T.G.mem_neighborFinset v p).mpr hp
    rw [hq, Finset.mem_singleton] at hm hpm
    exact hm.trans hpm.symm
  ext x
  rw [Finset.mem_singleton, mem_side]
  constructor
  · intro hx
    by_contra hne
    have hn : v ≠ (T.label x : T.V) := fun h =>
      hne (T.label.injective (Subtype.ext (h.symm.trans ha.symm)))
    obtain ⟨r, hr, hd⟩ := SimpleGraph.exists_parent T.isTree.connected hn
    rw [huniq r hr] at hd
    omega
  · rintro rfl
    rw [ha, dist_self, dist_eq_one_iff_adj.mpr hp]
    decide

omit [DecidableEq α] in
private theorem side_nonempty {u v : T.V} (h : T.G.Adj u v) :
    (edgeSide T u v).Nonempty := by
  classical
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun x => T.G.dist x v < T.G.dist x u) (fun x => T.G.dist u x)
    ⟨v, by simp [dist_eq_one_iff_adj.mpr h.symm]⟩
  have hlt := (Finset.mem_filter.mp hz).2
  have hzu : z ≠ u := by rintro rfl; simp at hlt
  have hdeg : T.G.degree z = 1 := by
    by_contra hn
    obtain ⟨p, hp, hd⟩ := SimpleGraph.exists_parent T.isTree.connected hzu
    obtain ⟨l, _, hl, _, hlp, _, _, _⟩ := neighbors_three T (T.degree_eq_three z hn) hp
    have hdu : T.G.dist u l = T.G.dist u z + 1 := by
      rcases T.isTree.dist_eq_dist_add_one_of_adj u hl with h' | h'
      · exact (hlp (next_unique T (z := u) hl hp (by omega) (by omega))).elim
      · exact h'
    have hdv : T.G.dist z v + 1 = T.G.dist z u := by
      rcases T.isTree.dist_eq_dist_add_one_of_adj z h with h' | h' <;> omega
    have htri := T.isTree.connected.dist_triangle (u := l) (v := z) (w := v)
    rw [dist_eq_one_iff_adj.mpr hl.symm] at htri
    rw [dist_comm (u := z) (v := u)] at hdv
    have hlm : l ∈ Finset.univ.filter fun x => T.G.dist x v < T.G.dist x u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [dist_comm (u := l) (v := u)]; omega⟩
    have := hmax l hlm
    omega
  obtain ⟨x, hx⟩ := label_vertex T hdeg
  exact ⟨x, (mem_side T).mpr (by simpa only [hx] using hlt)⟩

private theorem exists_nearest (w : Sym2 T.V → ℝ)
    (hWeights : ∀ e ∈ T.G.edgeSet, 0 < w e) {u v : T.V} (h : T.G.Adj u v) :
    ∃ a, IsNearestLeaf T w u v a := by
  let length (b : α) : {d : ℝ // 0 ≤ d} :=
    ⟨((treePath T u (T.label b)).edges.map w).sum, List.sum_nonneg fun r hr => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      exact (hWeights e ((treePath T u (T.label b)).edges_subset_edgeSet he)).le⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (edgeSide T u v) length (side_nonempty T h)
  refine ⟨a, ha, treePath T u (T.label a), (treePath_spec T u (T.label a)).1, ?_⟩
  intro b hb q hq
  rw [path_eq T hq (treePath_spec T u (T.label b)).1]
  exact hmin b hb

private theorem mem_splits {C : Finset α} :
    C ∈ edgeSplits T ↔ ∃ u v, T.G.Adj u v ∧ edgeSide T u v = C := by
  simp [edgeSplits, Prod.exists]

private theorem splits_compl {C : Finset α} (hC : C ∈ edgeSplits T) :
    Cᶜ ∈ edgeSplits T := by
  obtain ⟨u, v, huv, rfl⟩ := (mem_splits T).mp hC
  exact (mem_splits T).mpr ⟨v, u, huv.symm, (compl_edgeSide T huv).symm⟩

private theorem splits_proper {C : Finset α} (hC : C ∈ edgeSplits T) :
    C.Nonempty ∧ C ≠ Finset.univ := by
  obtain ⟨u, v, huv, rfl⟩ := (mem_splits T).mp hC
  refine ⟨side_nonempty T huv, ?_⟩
  intro he
  have h := side_nonempty T huv.symm
  rw [← compl_edgeSide T huv, he, Finset.compl_univ] at h
  exact Finset.not_nonempty_empty h

private theorem splits_singleton (a : α) : {a} ∈ edgeSplits T := by
  have hd := (T.label a).2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one] at hd
  obtain ⟨p, hp⟩ := hd
  have h : T.G.Adj (T.label a) p := by
    rw [← SimpleGraph.mem_neighborFinset, hp]
    simp
  exact (mem_splits T).mpr ⟨p, T.label a, h.symm, side_leaf T h rfl⟩

private theorem shortQuartet_source {ι : Type} (w : Sym2 T.V → ℝ)
    (hWeights : ∀ e ∈ T.G.edgeSet, 0 < w e) (S : ι → Finset α)
    (hCoverage : ∀ a : Fin 4 → α, IsShortQuartet T w a → ∃ i, ∀ j, a j ∈ S i)
    {u v l r l' r' : T.V} (h : T.G.Adj u v) (hu : T.G.degree u = 3)
    (hv : T.G.degree v = 3) (hl : T.G.Adj u l) (hr : T.G.Adj u r)
    (hlv : l ≠ v) (hrv : r ≠ v) (hlr : l ≠ r)
    (hl' : T.G.Adj v l') (hr' : T.G.Adj v r') (hl'u : l' ≠ u) (hr'u : r' ≠ u)
    (hlr' : l' ≠ r') :
    ∃ i, ((edgeSide T u l) ∩ S i).Nonempty ∧ ((edgeSide T u r) ∩ S i).Nonempty ∧
      ((edgeSide T v l') ∩ S i).Nonempty ∧ ((edgeSide T v r') ∩ S i).Nonempty := by
  obtain ⟨a, ha⟩ := exists_nearest T w hWeights hl
  obtain ⟨b, hb⟩ := exists_nearest T w hWeights hr
  obtain ⟨c, hc⟩ := exists_nearest T w hWeights hl'
  obtain ⟨d, hd⟩ := exists_nearest T w hWeights hr'
  let q : Fin 4 → α := fun j => if j = 0 then a else if j = 1 then b else if j = 2 then c else d
  obtain ⟨i, hi⟩ := hCoverage q
    ⟨u, v, l, r, l', r', h, hu, hv, hl, hr, hlv, hrv, hlr, hl', hr', hl'u, hr'u, hlr',
      ha, hb, hc, hd⟩
  exact ⟨i, ⟨a, Finset.mem_inter.mpr ⟨ha.1, hi 0⟩⟩, ⟨b, Finset.mem_inter.mpr ⟨hb.1, hi 1⟩⟩,
    ⟨c, Finset.mem_inter.mpr ⟨hc.1, hi 2⟩⟩, ⟨d, Finset.mem_inter.mpr ⟨hd.1, hi 3⟩⟩⟩

end Branches

section Coverage

open SimpleGraph
variable {α ι : Type} [Fintype α] [DecidableEq α]
variable (T : UnrootedBinaryTree α) (S : ι → Finset α) (X : Finset α)
variable (w : Sym2 T.V → ℝ) (hWeights : ∀ e ∈ T.G.edgeSet, 0 < w e)
variable (hCover : ∀ a : Fin 4 → α, IsShortQuartet T w a → ∃ i, ∀ j, a j ∈ S i)
variable (hAll : ∀ a : α, ∃ i, a ∈ S i)
variable (hOverlap : ∀ i j, i ≠ j → S i ∩ S j ⊆ X)

include hOverlap in
omit [Fintype α] in
private theorem subset_source_of_meets {C : Finset α} {i : ι} (hC : Disjoint C X)
    (hsub : ∃ j, C ⊆ S j) (hmeet : (C ∩ S i).Nonempty) : C ⊆ S i := by
  obtain ⟨j, hj⟩ := hsub
  obtain ⟨x, hx⟩ := hmeet
  obtain ⟨hxC, hxi⟩ := Finset.mem_inter.mp hx
  have he : i = j := by
    by_contra hn
    exact Finset.disjoint_left.mp hC hxC (hOverlap i j hn (Finset.mem_inter.mpr ⟨hxi, hj hxC⟩))
  rwa [he]

omit [DecidableEq α] in
private theorem pendant_exists {p v : T.V} (hp : T.G.Adj v p) (hv : T.G.degree v = 1) :
    ∃ a, edgeSide T p v = {a} := by
  obtain ⟨a, ha⟩ := label_vertex T hv
  exact ⟨a, side_leaf T hp ha⟩

private theorem smaller_side {p v l r : T.V} (hr : T.G.Adj v r) (hl : T.G.Adj v l)
    (hlr : l ≠ r) (he : edgeSide T p v = edgeSide T v l ∪ edgeSide T v r) :
    (edgeSide T v l).card < (edgeSide T p v).card := by
  rw [he, Finset.card_union_of_disjoint (side_disjoint T hl hr hlr)]
  have := (side_nonempty T hr).card_pos
  omega

include hWeights hCover hAll hOverlap in
-- Induct down a branch outside the core. At each split, a covered short quartet meets
-- both child branches, so their source indices must coincide.
private theorem off_core_of_internal_parent :
    ∀ (n : ℕ) {p v : T.V}, (edgeSide T p v).card = n → T.G.Adj p v →
      T.G.degree p = 3 → Disjoint (edgeSide T p v) X → ∃ i, edgeSide T p v ⊆ S i := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p v hc hp hdegP hd
    by_cases hleaf : T.G.degree v = 1
    · obtain ⟨a, ha⟩ := pendant_exists T hp.symm hleaf
      obtain ⟨i, hi⟩ := hAll a
      exact ⟨i, ha ▸ Finset.singleton_subset_iff.mpr hi⟩
    have hdegV := T.degree_eq_three v hleaf
    obtain ⟨l, r, hl, hr, hlp, hrp, hlr, hn⟩ := neighbors_three T hdegV hp.symm
    have he := side_partition T hp.symm hl hr hlp hrp hdegV hn
    have hltl := smaller_side T hr hl hlr he
    have hltr := smaller_side T hl hr hlr.symm (he.trans (Finset.union_comm _ _))
    have hdl := hd.mono_left (he ▸ Finset.subset_union_left)
    have hdr := hd.mono_left (he ▸ Finset.subset_union_right)
    have hpl := ih _ (hc ▸ hltl) rfl hl hdegV hdl
    have hpr := ih _ (hc ▸ hltr) rfl hr hdegV hdr
    obtain ⟨b, c, hb, hcc, hbv, hcv, hbc, _⟩ := neighbors_three T hdegP hp
    obtain ⟨i, hli, hri, _, _⟩ :=
      shortQuartet_source T w hWeights S hCover hp.symm hdegV hdegP
        hl hr hlp hrp hlr hb hcc hbv hcv hbc
    refine ⟨i, ?_⟩
    rw [he]
    exact Finset.union_subset (subset_source_of_meets S X hOverlap hdl hpl hli)
      (subset_source_of_meets S X hOverlap hdr hpr hri)

omit [DecidableEq α] in
private theorem two_leaves_bound {p v : T.V} (h : T.G.Adj p v)
    (hp : T.G.degree p = 1) (hv : T.G.degree v = 1) : Fintype.card α ≤ 2 := by
  classical
  obtain ⟨a, ha⟩ := pendant_exists T h hp
  obtain ⟨b, hb⟩ := pendant_exists T h.symm hv
  have he : (Finset.univ : Finset α) = {a} ∪ {b} := by rw [← ha, ← hb, ← compl_edgeSide T h]; simp
  have hc := Finset.card_union_le ({a} : Finset α) {b}
  simpa only [← he, Finset.card_univ, Finset.card_singleton] using hc

private theorem three_leaves_bound {p v l r : T.V} (hp : T.G.Adj v p)
    (hl : T.G.Adj v l) (hr : T.G.Adj v r)
    (he : edgeSide T p v = edgeSide T v l ∪ edgeSide T v r)
    (hp₁ : T.G.degree p = 1) (hl₁ : T.G.degree l = 1) (hr₁ : T.G.degree r = 1) :
    Fintype.card α ≤ 3 := by
  obtain ⟨a, ha⟩ := pendant_exists T hp.symm hp₁
  obtain ⟨b, hb⟩ := pendant_exists T hl.symm hl₁
  obtain ⟨c, hc⟩ := pendant_exists T hr.symm hr₁
  have hu : (Finset.univ : Finset α) = {a} ∪ ({b} ∪ {c}) := by
    rw [← ha, ← hb, ← hc, ← he, ← compl_edgeSide T hp.symm]
    simp
  have h₁ := Finset.card_union_le ({a} : Finset α) ({b} ∪ {c})
  have h₂ := Finset.card_union_le ({b} : Finset α) {c}
  rw [← hu, Finset.card_univ, Finset.card_singleton] at h₁
  simp only [Finset.card_singleton] at h₂
  omega

private theorem internal_neighbor_of_leaf_neighbor (hBig : 3 < Fintype.card α) {p v : T.V}
    (hp : T.G.Adj p v) (hp₁ : T.G.degree p = 1) :
    ∃ c d, T.G.degree v = 3 ∧ T.G.degree c = 3 ∧ T.G.Adj v c ∧ T.G.Adj v d ∧
      c ≠ p ∧ d ≠ p ∧ c ≠ d ∧ edgeSide T p v = edgeSide T v c ∪ edgeSide T v d := by
  have hv := T.degree_eq_three v (fun hv => by have := two_leaves_bound T hp hp₁ hv; omega)
  obtain ⟨l, r, hl, hr, hlp, hrp, hlr, hn⟩ := neighbors_three T hv hp.symm
  have he := side_partition T hp.symm hl hr hlp hrp hv hn
  by_cases hli : T.G.degree l = 1
  · have hri : T.G.degree r ≠ 1 :=
      fun hri => by have := three_leaves_bound T hp.symm hl hr he hp₁ hli hri; omega
    exact ⟨r, l, hv, T.degree_eq_three r hri, hr, hl, hrp, hlp, hlr.symm,
      he.trans (Finset.union_comm _ _)⟩
  · exact ⟨l, r, hv, T.degree_eq_three l hli, hl, hr, hlp, hrp, hlr, he⟩

include hWeights hCover hAll hOverlap in
private theorem off_core_side (hBig : 3 < Fintype.card α) {p v : T.V}
    (hp : T.G.Adj p v) (hd : Disjoint (edgeSide T p v) X) : ∃ i, edgeSide T p v ⊆ S i := by
  by_cases hleaf : T.G.degree p = 1
  · obtain ⟨c, d, hv, hci, hc, hd', hcp, hdp, hcd, he⟩ :=
      internal_neighbor_of_leaf_neighbor T hBig hp hleaf
    obtain ⟨e, f, hef, hff, hev, hfv, hef', hens⟩ := neighbors_three T hci hc.symm
    obtain ⟨i, _, hdi, hei, _⟩ := shortQuartet_source T w hWeights S hCover hc hv hci
      hp.symm hd' hcp.symm hcd.symm hdp.symm hef hff hev hfv hef'
    have hdc := hd.mono_left (he ▸ Finset.subset_union_left)
    have hdd := hd.mono_left (he ▸ Finset.subset_union_right)
    have hce := side_partition T hc.symm hef hff hev hfv hci hens
    have hMeet : ((edgeSide T v c) ∩ S i).Nonempty :=
      hei.mono (Finset.inter_subset_inter (hce ▸ Finset.subset_union_left) (Finset.Subset.refl _))
    have hpc := off_core_of_internal_parent T S X w hWeights hCover hAll hOverlap _ rfl hc hv hdc
    have hpd := off_core_of_internal_parent T S X w hWeights hCover hAll hOverlap _ rfl hd' hv hdd
    rw [he]
    exact ⟨i, Finset.union_subset (subset_source_of_meets S X hOverlap hdc hpc hMeet)
      (subset_source_of_meets S X hOverlap hdd hpd hdi)⟩
  · exact off_core_of_internal_parent T S X w hWeights hCover hAll hOverlap _ rfl hp
      (T.degree_eq_three _ hleaf) hd

include hWeights hCover hAll hOverlap in
private theorem full_source_of_empty_core (hBig : 3 < Fintype.card α) (hX : X = ∅) :
    ∃ i, S i = Finset.univ := by
  have hα : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a⟩ := hα
  let p : T.V := T.label a
  have hp₁ : T.G.degree p = 1 := (T.label a).2
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp
    (by rw [SimpleGraph.card_neighborFinset_eq_degree, hp₁] : (T.G.neighborFinset p).card = 1)
  have hp : T.G.Adj p v := (T.G.mem_neighborFinset _ _).mp (by rw [hv]; simp)
  obtain ⟨c, d, hdv, hci, hc, hd, hcp, hdp, hcd, he⟩ :=
    internal_neighbor_of_leaf_neighbor T hBig hp hp₁
  obtain ⟨e, f, hef, hff, hev, hfv, hef', hens⟩ := neighbors_three T hci hc.symm
  obtain ⟨i, hpi, hdi, hei, hfi⟩ := shortQuartet_source T w hWeights S hCover hc hdv hci
      hp.symm hd hcp.symm hcd.symm hdp.symm hef hff hev hfv hef'
  have hm {u z : T.V} (huz : T.G.Adj u z) (hu : T.G.degree u = 3)
      (hzi : ((edgeSide T u z) ∩ S i).Nonempty) : edgeSide T u z ⊆ S i := by
    have hdis : Disjoint (edgeSide T u z) X := by simp [hX]
    exact subset_source_of_meets S X hOverlap hdis
      (off_core_of_internal_parent T S X w hWeights hCover hAll hOverlap _ rfl huz hu hdis) hzi
  have hcomp : (Finset.univ : Finset α) = edgeSide T v p ∪ edgeSide T p v := by
    ext x
    simp [← compl_edgeSide T hp]
  refine ⟨i, Finset.eq_univ_of_forall fun x => ?_⟩
  have hall := Finset.mem_univ x
  rw [hcomp, he, side_partition T hc.symm hef hff hev hfv hci hens] at hall
  exact Finset.union_subset (hm hp.symm hdv hpi)
    (Finset.union_subset (Finset.union_subset (hm hef hci hei) (hm hff hci hfi))
      (hm hd hdv hdi)) hall

private theorem sub_side_child {C : Finset α} {p v l r : T.V}
    (hp : T.G.Adj p v) (hl : T.G.Adj v l) (hr : T.G.Adj v r)
    (he : edgeSide T p v = edgeSide T v l ∪ edgeSide T v r)
    (hC : C ∈ edgeSplits T) (hsub : C ⊂ edgeSide T p v) :
    C ⊆ edgeSide T v l ∨ C ⊆ edgeSide T v r := by
  obtain ⟨a, ha⟩ := side_nonempty T hp.symm
  have ha' : a ∉ edgeSide T p v := by
    rwa [← compl_edgeSide T hp, Finset.mem_compl] at ha
  have hlam {c : T.V} (hc : T.G.Adj v c) (hce : edgeSide T v c ⊆ edgeSide T p v) :=
    (compatible_iff_nested_or_disjoint (fun hm => ha' (hsub.le hm)) (fun hm => ha' (hce hm))).mp
      (compatible_of_mem_edgeSplits hC ((mem_splits T).mpr ⟨v, c, hc, rfl⟩))
  by_contra hn
  have hn' := hn
  simp only [not_or, Finset.subset_iff, not_forall] at hn'
  obtain ⟨x, hxC, hxL⟩ := hn'.1
  obtain ⟨y, hyC, hyR⟩ := hn'.2
  have hn'' := not_or.mp hn
  have hxR := (Finset.mem_union.mp (he ▸ hsub.le hxC)).resolve_left hxL
  have hyL := (Finset.mem_union.mp (he ▸ hsub.le hyC)).resolve_right hyR
  have hL := ((hlam hl (he ▸ Finset.subset_union_left)).resolve_left hn''.1).resolve_right
    (fun hd => Finset.disjoint_left.mp hd hyC hyL)
  have hR := ((hlam hr (he ▸ Finset.subset_union_right)).resolve_left hn''.2).resolve_right
    (fun hd => Finset.disjoint_left.mp hd hxC hxR)
  exact hsub.not_ge (he ▸ Finset.union_subset hL hR)

omit [Fintype α] in
private theorem diff_disjoint_of_inter_eq {C E : Finset α} (he : C ∩ X = E ∩ X) :
    Disjoint (E \ C) X := by
  rw [Finset.disjoint_left]
  intro x hx hxX
  obtain ⟨hxE, hxC⟩ := Finset.mem_sdiff.mp hx
  exact hxC (Finset.mem_inter.mp (he.symm ▸ Finset.mem_inter.mpr ⟨hxE, hxX⟩)).1

omit [Fintype α] in
private theorem subset_sdiff_of_disjoint {C E D : Finset α} (h : D ⊆ E)
    (hd : Disjoint D C) : D ⊆ E \ C :=
  Finset.subset_sdiff.mpr ⟨h, hd⟩

omit [DecidableEq α] in
private theorem not_leaf_of_strict_side {C : Finset α} {p v : T.V} (hC : C.Nonempty)
    (hp : T.G.Adj p v) (hsub : C ⊂ edgeSide T p v) : T.G.degree v ≠ 1 := by
  intro hleaf
  obtain ⟨a, ha⟩ := pendant_exists T hp.symm hleaf
  obtain ⟨x, hx⟩ := hC
  have hxa := Finset.mem_singleton.mp (ha ▸ hsub.le hx)
  exact hsub.not_ge (ha ▸ Finset.singleton_subset_iff.mpr (hxa ▸ hx))

include hWeights hCover hAll hOverlap in
-- Follow the nested sides from the larger side to the smaller side. The quartet on each
-- intervening edge meets the two successive grafts.
private theorem fibre_difference {C : Finset α} (hC : C ∈ edgeSplits T) :
    ∀ (n : ℕ) {p v : T.V}, (edgeSide T p v).card = n → T.G.Adj p v →
      C ⊂ edgeSide T p v → C ∩ X = edgeSide T p v ∩ X →
      ∃ i, edgeSide T p v \ C ⊆ S i := by
  have hCN := (splits_proper T hC).1
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p v hn hp hsub hX
    have hv := T.degree_eq_three _ (not_leaf_of_strict_side T hCN hp hsub)
    obtain ⟨l, r, hl, hr, hlp, hrp, hlr, hns⟩ := neighbors_three T hv hp.symm
    have he := side_partition T hp.symm hl hr hlp hrp hv hns
    have hdiff := diff_disjoint_of_inter_eq X hX
    have aux (c d : T.V) (hc : T.G.Adj v c) (hd : T.G.Adj v d)
        (hcp : c ≠ p) (hdp : d ≠ p) (hcd : c ≠ d)
        (he' : edgeSide T p v = edgeSide T v c ∪ edgeSide T v d)
        (hCc : C ⊆ edgeSide T v c) : ∃ i, edgeSide T p v \ C ⊆ S i := by
      have hdis := side_disjoint T hd hc hcd.symm
      have hDd := subset_sdiff_of_disjoint (he' ▸ Finset.subset_union_right) (hdis.mono_right hCc)
      have hDX := hdiff.mono_left hDd
      have hD := off_core_of_internal_parent T S X w hWeights hCover hAll hOverlap _ rfl hd hv hDX
      by_cases hEq : C = edgeSide T v c
      · obtain ⟨i, hi⟩ := hD
        refine ⟨i, fun x hx => hi ?_⟩
        obtain ⟨hxE, hxC⟩ := Finset.mem_sdiff.mp hx
        exact (Finset.mem_union.mp (he' ▸ hxE)).resolve_left (hEq ▸ hxC)
      have hCc' := Finset.ssubset_iff_subset_ne.mpr ⟨hCc, hEq⟩
      have hXc : C ∩ X = edgeSide T v c ∩ X := by
        apply Finset.Subset.antisymm (Finset.inter_subset_inter hCc (Finset.Subset.refl _))
        rw [hX]
        exact Finset.inter_subset_inter (he' ▸ Finset.subset_union_left) (Finset.Subset.refl _)
      have hDiffC := diff_disjoint_of_inter_eq X hXc
      have hRec := ih _ (hn ▸ smaller_side T hd hc hcd he') rfl hc hCc' hXc
      have hdegC := T.degree_eq_three _ (not_leaf_of_strict_side T hCN hc hCc')
      obtain ⟨e, f, hef, hff, hev, hfv, hef', hens⟩ := neighbors_three T hdegC hc.symm
      have hcEq := side_partition T hc.symm hef hff hev hfv hdegC hens
      obtain ⟨i, _, hdi, hei, hfi⟩ := shortQuartet_source T w hWeights S hCover hc hv hdegC
        hp.symm hd hcp.symm hcd.symm hdp.symm hef hff hev hfv hef'
      have hMeet : (((edgeSide T v c) \ C) ∩ S i).Nonempty := by
        rcases sub_side_child T hc hef hff hcEq hC hCc' with hCe | hCf
        · have hF := subset_sdiff_of_disjoint (hcEq ▸ Finset.subset_union_right)
            ((side_disjoint T hff hef hef'.symm).mono_right hCe)
          exact hfi.mono (Finset.inter_subset_inter hF (Finset.Subset.refl _))
        · have hE := subset_sdiff_of_disjoint (hcEq ▸ Finset.subset_union_left)
            ((side_disjoint T hef hff hef').mono_right hCf)
          exact hei.mono (Finset.inter_subset_inter hE (Finset.Subset.refl _))
      have hiC := subset_source_of_meets S X hOverlap hDiffC hRec hMeet
      have hiD := subset_source_of_meets S X hOverlap hDX hD hdi
      refine ⟨i, fun x hx => ?_⟩
      obtain ⟨hxE, hxC⟩ := Finset.mem_sdiff.mp hx
      rcases Finset.mem_union.mp (he' ▸ hxE) with hxc | hxd
      · exact hiC (Finset.mem_sdiff.mpr ⟨hxc, hxC⟩)
      · exact hiD hxd
    rcases sub_side_child T hp hl hr he hC hsub with h | h
    · exact aux l r hl hr hlp hrp hlr he h
    · exact aux r l hr hl hrp hlp hlr.symm (he.trans (Finset.union_comm _ _)) h

omit [Fintype α] in
private theorem mem_fiber {F : Finset (Finset α)} {B D C : Finset α} :
    C ∈ edgeFiber B F D ↔ C ∈ F ∧ C ∩ B = D :=
  Finset.mem_filter

include hWeights hCover hAll hOverlap in
private theorem fiber_extremes {D : Finset α} (hD : D.Nonempty) (hProper : D ≠ X)
    (hF : (edgeFiber X (edgeSplits T) D).Nonempty) :
    ∃ C ∈ edgeFiber X (edgeSplits T) D, ∃ E ∈ edgeFiber X (edgeSplits T) D,
      (∀ F ∈ edgeFiber X (edgeSplits T) D, C ⊆ F ∧ F ⊆ E) ∧
      ∃ i, E \ C ⊆ S i := by
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image _ Finset.card hF
  obtain ⟨E, hE, hmax⟩ := Finset.exists_max_image _ Finset.card hF
  have hDsub : D ⊆ X := (mem_fiber.mp hC).2 ▸ Finset.inter_subset_right
  obtain ⟨a, ha⟩ := Finset.sdiff_nonempty.mpr
    (fun hXS => hProper (hDsub.antisymm hXS))
  obtain ⟨b, hb⟩ := hD
  have hChain (F G : Finset α) (hF' : F ∈ edgeFiber X (edgeSplits T) D)
      (hG : G ∈ edgeFiber X (edgeSplits T) D) : F ⊆ G ∨ G ⊆ F := by
    have hmem {H : Finset α} (hH : H ∈ edgeFiber X (edgeSplits T) D) (x : α) (hx : x ∈ X) :
        x ∈ H ↔ x ∈ D := by rw [← (mem_fiber.mp hH).2, Finset.mem_inter, and_iff_left hx]
    obtain ⟨haX, haD⟩ := Finset.mem_sdiff.mp ha
    have hFa := fun hf => haD ((hmem hF' a haX).mp hf)
    have hGa := fun hg => haD ((hmem hG a haX).mp hg)
    have hbX := hDsub hb
    rcases (compatible_iff_nested_or_disjoint hFa hGa).mp
      (compatible_of_mem_edgeSplits (mem_fiber.mp hF').1 (mem_fiber.mp hG).1) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (Finset.disjoint_left.mp h ((hmem hF' b hbX).mpr hb) ((hmem hG b hbX).mpr hb)).elim
  have hBounds (F : Finset α) (hF' : F ∈ edgeFiber X (edgeSplits T) D) : C ⊆ F ∧ F ⊆ E := by
    constructor
    · exact (hChain C F hC hF').elim id
        (fun h => (Finset.eq_of_subset_of_card_le h (hmin F hF')).ge)
    · exact (hChain F E hF' hE).elim id
        (fun h => (Finset.eq_of_subset_of_card_le h (hmax F hF')).ge)
  refine ⟨C, hC, E, hE, hBounds, ?_⟩
  by_cases he : C = E
  · obtain ⟨i, _⟩ := hAll b
    exact ⟨i, by simp [he]⟩
  obtain ⟨p, v, hp, hv⟩ := (mem_splits T).mp (mem_fiber.mp hE).1
  rw [← hv]
  exact fibre_difference T S X w hWeights hCover hAll hOverlap (mem_fiber.mp hC).1 _ rfl hp
    (Finset.ssubset_iff_subset_ne.mpr ⟨hv ▸ (hBounds E hE).1, fun h => he (h.trans hv)⟩)
    (hv ▸ (mem_fiber.mp hC).2.trans (mem_fiber.mp hE).2.symm)

end Coverage

section Merger

variable {α : Type} [DecidableEq α]

private theorem mem_restrict {U C : Finset α} {F : Finset (Finset α)} :
    C ∈ restrictSplits U F ↔ (∃ E ∈ F, E ∩ U = C) ∧ C.Nonempty ∧ C ≠ U := by
  simp [restrictSplits]

private theorem restrict_subset {U C : Finset α} {F : Finset (Finset α)}
    (h : C ∈ restrictSplits U F) : C ⊆ U := by
  obtain ⟨⟨E, _, rfl⟩, _⟩ := mem_restrict.mp h
  exact Finset.inter_subset_right

private theorem project_inter {X U C : Finset α} (h : X ⊆ U) : (C ∩ U) ∩ X = C ∩ X := by
  rw [Finset.inter_assoc, Finset.inter_eq_right.mpr h]

private theorem mem_restrict_of_project {F : Finset (Finset α)} {U X C : Finset α}
    (hX : X ⊆ U) (hC : C ∈ F) (h₁ : (C ∩ X).Nonempty) (h₂ : C ∩ X ≠ X) :
    C ∩ U ∈ restrictSplits U F := by
  have hn := h₁.mono (Finset.inter_subset_inter (Finset.Subset.refl C) hX)
  refine mem_restrict.mpr ⟨⟨C, hC, rfl⟩, hn, ?_⟩
  intro he
  apply h₂
  rw [← project_inter (C := C) hX, he, Finset.inter_eq_right.mpr hX]

private theorem restrict_twice {U X : Finset α} (hX : X ⊆ U) (F : Finset (Finset α)) :
    restrictSplits X (restrictSplits U F) = restrictSplits X F := by
  ext C
  constructor
  · intro hC
    obtain ⟨⟨D, hD, rfl⟩, hne, hproper⟩ := mem_restrict.mp hC
    obtain ⟨⟨E, hE, rfl⟩, _⟩ := mem_restrict.mp hD
    exact mem_restrict.mpr ⟨⟨E, hE, (project_inter hX).symm⟩, hne, hproper⟩
  · intro hC
    obtain ⟨⟨E, hE, rfl⟩, hne, hproper⟩ := mem_restrict.mp hC
    exact mem_restrict.mpr
      ⟨⟨E ∩ U, mem_restrict_of_project hX hE hne hproper, project_inter hX⟩, hne, hproper⟩

private theorem fiber_projection {U X D : Finset α} {F : Finset (Finset α)}
    (hX : X ⊆ U) (hD : D.Nonempty) (hp : D ≠ X) :
    edgeFiber X (restrictSplits U F) D = (edgeFiber X F D).image (· ∩ U) := by
  ext C
  constructor
  · intro h
    obtain ⟨hC, hCD⟩ := mem_fiber.mp h
    obtain ⟨⟨E, hE, rfl⟩, _⟩ := mem_restrict.mp hC
    exact Finset.mem_image.mpr ⟨E, mem_fiber.mpr ⟨hE, (project_inter hX).symm.trans hCD⟩, rfl⟩
  · intro h
    obtain ⟨E, hF, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hE, hED⟩ := mem_fiber.mp hF
    exact mem_fiber.mpr ⟨mem_restrict_of_project hX hE (hED.symm ▸ hD) (hED.symm ▸ hp),
      (project_inter hX).trans hED⟩

private theorem projected_bounds {U X D C E : Finset α} {F : Finset (Finset α)}
    (hX : X ⊆ U) (hD : D.Nonempty) (hp : D ≠ X)
    (hC : C ∈ edgeFiber X F D) (hE : E ∈ edgeFiber X F D)
    (hb : ∀ A ∈ edgeFiber X F D, C ⊆ A ∧ A ⊆ E) :
    lowerSide U X (restrictSplits U F) D = C ∩ U ∧
      upperSide X (restrictSplits U F) D = E ∩ U := by
  have he := fiber_projection (F := F) hX hD hp
  constructor
  · ext x
    simp only [lowerSide, he, Finset.mem_filter, Finset.mem_inter]
    constructor
    · exact fun ⟨hx, hall⟩ => ⟨(Finset.mem_inter.mp (hall _
        (Finset.mem_image_of_mem _ hC))).1, hx⟩
    · rintro ⟨hxC, hx⟩
      refine ⟨hx, ?_⟩
      intro A hA
      obtain ⟨B, hB, hBA⟩ := Finset.mem_image.mp hA
      rw [← hBA]
      exact Finset.mem_inter.mpr ⟨(hb B hB).1 hxC, hx⟩
  · ext x
    simp only [upperSide, he, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨A, hA, hx⟩
      obtain ⟨B, hB, hBA⟩ := Finset.mem_image.mp hA
      rw [← hBA] at hx
      exact Finset.inter_subset_inter (hb B hB).2 (Finset.Subset.refl U) hx
    · exact fun hx => ⟨E ∩ U, Finset.mem_image_of_mem _ hE, hx⟩

private theorem mergeEdge_comm (L R : SplitTopology α) (X D : Finset α) :
    mergeEdge L R X D = mergeEdge R L X D := by
  unfold mergeEdge
  dsimp only
  by_cases h : lowerSide L.taxa X L.sides D ≠ upperSide X L.sides D ∧
      lowerSide R.taxa X R.sides D ≠ upperSide X R.sides D
  · have hs := And.intro h.2 h.1
    simp only [ite_eq_left h, ite_eq_left hs, Finset.union_comm]
  · have hs := fun (h' : _ ∧ _) => h ⟨h'.2, h'.1⟩
    simp only [ite_eq_right h, ite_eq_right hs]
    rw [Finset.union_comm]
    congr 1 <;> exact Finset.image_congr (fun _ _ => Finset.union_comm _ _)

-- The opposite input is constant throughout the fiber, so union with its lower side
-- reconstructs every projection of a target side in the fiber.
private theorem mergeEdge_projection {X L R D C E : Finset α} {F : Finset (Finset α)}
    (hL : X ⊆ L) (hR : X ⊆ R) (hD : D.Nonempty) (hp : D ≠ X)
    (hC : C ∈ edgeFiber X F D) (hE : E ∈ edgeFiber X F D)
    (hb : ∀ A ∈ edgeFiber X F D, C ⊆ A ∧ A ⊆ E)
    (hGap : Disjoint (E \ C) L ∨ Disjoint (E \ C) R) :
    mergeEdge ⟨L, restrictSplits L F⟩ ⟨R, restrictSplits R F⟩ X D =
      (edgeFiber X F D).image (· ∩ (L ∪ R)) := by
  have aux (P Q : Finset α) (hP : X ⊆ P) (hQ : X ⊆ Q) (hd : Disjoint (E \ C) Q) :
      mergeEdge ⟨P, restrictSplits P F⟩ ⟨Q, restrictSplits Q F⟩ X D =
        (edgeFiber X F D).image (· ∩ (P ∪ Q)) := by
    have hConst (A : Finset α) (hA : A ∈ edgeFiber X F D) : A ∩ Q = C ∩ Q := by
      apply Finset.Subset.antisymm _ (Finset.inter_subset_inter (hb A hA).1 (Finset.Subset.refl _))
      intro x hx
      obtain ⟨hxA, hxQ⟩ := Finset.mem_inter.mp hx
      refine Finset.mem_inter.mpr ⟨?_, hxQ⟩
      by_contra hxC
      exact Finset.disjoint_left.mp hd (Finset.mem_sdiff.mpr ⟨(hb A hA).2 hxA, hxC⟩) hxQ
    obtain ⟨hl, hu⟩ := projected_bounds hP hD hp hC hE hb
    obtain ⟨hl', hu'⟩ := projected_bounds hQ hD hp hC hE hb
    unfold mergeEdge
    dsimp only
    rw [hl, hu, hl', hu', hConst E hE, fiber_projection hP hD hp, fiber_projection hQ hD hp]
    simp only [ne_eq, not_true_eq_false, and_false, ite_false, Finset.image_image]
    have hLeft : (edgeFiber X F D).image ((· ∪ C ∩ Q) ∘ (· ∩ P)) =
        (edgeFiber X F D).image (· ∩ (P ∪ Q)) := by
      apply Finset.image_congr
      intro A hA
      change A ∩ P ∪ C ∩ Q = A ∩ (P ∪ Q)
      rw [Finset.inter_union_distrib_left, hConst A hA]
    rw [hLeft, Finset.union_eq_left]
    intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    refine Finset.mem_image.mpr ⟨C, hC, ?_⟩
    change C ∩ (P ∪ Q) = C ∩ P ∪ B ∩ Q
    rw [Finset.inter_union_distrib_left, hConst B hB]
  rcases hGap with h | h
  · rw [mergeEdge_comm, aux R L hR hL h, Finset.union_comm R L]
  · exact aux L R hL hR h

private theorem mem_complete {U C : Finset α} {F : Finset (Finset α)} :
    C ∈ completeSides U F ↔ (C ∈ F ∨ ∃ D ∈ F, U \ D = C) ∧ C.Nonempty ∧ C ≠ U := by
  simp [completeSides]

variable [Fintype α]

private theorem restrict_compl (T : UnrootedBinaryTree α) {U C : Finset α}
    (hC : C ∈ restrictSplits U (edgeSplits T)) : U \ C ∈ restrictSplits U (edgeSplits T) := by
  obtain ⟨⟨E, hE, he⟩, hn, hp⟩ := mem_restrict.mp hC
  have hSub := restrict_subset hC
  refine mem_restrict.mpr ⟨⟨Eᶜ, splits_compl T hE, ?_⟩, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff, ← he]
    tauto
  · exact Finset.sdiff_nonempty.mpr (fun hf => hp (hSub.antisymm hf))
  · obtain ⟨x, hx⟩ := hn
    exact fun heq => (Finset.mem_sdiff.mp (heq.symm ▸ hSub hx)).2 hx

private theorem restrict_pendant (T : UnrootedBinaryTree α) {U : Finset α} {a : α}
    (ha : a ∈ U) (hp : ({a} : Finset α) ≠ U) :
    {a} ∈ restrictSplits U (edgeSplits T) :=
  mem_restrict.mpr ⟨⟨{a}, splits_singleton T a,
    Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr ha)⟩, Finset.singleton_nonempty _, hp⟩

omit [Fintype α] in
private theorem mergeEdge_subsets (L R : SplitTopology α) (X D : Finset α)
    (hL : ∀ C ∈ L.sides, C ⊆ L.taxa) (hR : ∀ C ∈ R.sides, C ⊆ R.taxa)
    {C : Finset α} (hC : C ∈ mergeEdge L R X D) : C ⊆ L.taxa ∪ R.taxa := by
  have hl (P : SplitTopology α) : lowerSide P.taxa X P.sides D ⊆ P.taxa :=
    Finset.filter_subset _ _
  have hu (P : SplitTopology α) (hP : ∀ C ∈ P.sides, C ⊆ P.taxa) :
      upperSide X P.sides D ⊆ P.taxa := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.mp hx
    exact hP A (mem_fiber.mp hA).1 hxA
  unfold mergeEdge at hC
  dsimp only at hC
  split at hC
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact Finset.union_subset_union (hl L) (hl R)
    · exact Finset.union_subset_union (hu L hL) (hu R hR)
  · simp only [Finset.mem_union, Finset.mem_image] at hC
    rcases hC with ⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩
    · exact Finset.union_subset_union (hL A (mem_fiber.mp hA).1) (hl R)
    · exact Finset.union_subset_union (hl L) (hR A (mem_fiber.mp hA).1)

omit [Fintype α] in
private theorem scm_subset (L R : SplitTopology α)
    (hL : ∀ C ∈ L.sides, C ⊆ L.taxa) (hR : ∀ C ∈ R.sides, C ⊆ R.taxa)
    {C : Finset α} (hC : C ∈ (scm L R).sides) : C ⊆ L.taxa ∪ R.taxa := by
  rcases (mem_complete.mp hC).1 with h | ⟨A, _, rfl⟩
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion] at h
    rcases h with (⟨a, ha, rfl⟩ | ⟨h | h, _⟩) | ⟨D, _, hD⟩
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_union.mpr ha)
    · exact (hL C h).trans Finset.subset_union_left
    · exact (hR C h).trans Finset.subset_union_right
    · exact mergeEdge_subsets L R _ D hL hR hD
  · exact Finset.sdiff_subset

omit [Fintype α] in
private theorem small_side {U C : Finset α} (hSmall : U.card ≤ 3) (hsub : C ⊆ U)
    (hn : C.Nonempty) (hp : C ≠ U) :
    ∃ a ∈ U, C = {a} ∨ C = U \ {a} := by
  by_cases hc : C.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    exact ⟨a, hsub (Finset.mem_singleton_self _), Or.inl rfl⟩
  · have h₁ := hn.card_pos
    have h₂ := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hp⟩)
    have h₃ := Finset.card_sdiff_of_subset hsub
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (U \ C).card = 1 by omega)
    refine ⟨a, Finset.sdiff_subset (ha.symm ▸ Finset.mem_singleton_self _), Or.inr ?_⟩
    rw [← ha]
    ext x
    simp only [Finset.mem_sdiff]
    exact ⟨fun hx => ⟨hsub hx, fun h => h.2 hx⟩, fun h => by
      by_contra hx
      exact h.2 ⟨h.1, hx⟩⟩

private theorem scm_small (T : UnrootedBinaryTree α) {L R : Finset α}
    (hSmall : (L ∪ R).card ≤ 3) :
    (scm ⟨L, restrictSplits L (edgeSplits T)⟩ ⟨R, restrictSplits R (edgeSplits T)⟩).sides =
      restrictSplits (L ∪ R) (edgeSplits T) := by
  generalize hU : L ∪ R = U at hSmall ⊢
  ext C
  constructor
  · intro hC
    obtain ⟨_, hn, hp⟩ := mem_complete.mp hC
    have hsub := scm_subset _ _ (fun _ => restrict_subset) (fun _ => restrict_subset) hC
    rw [hU] at hsub hp
    obtain ⟨a, ha, rfl | rfl⟩ := small_side hSmall hsub hn hp
    · exact restrict_pendant T ha hp
    · exact restrict_compl T (restrict_pendant T ha (fun h => by simp [h] at hn))
  · intro hC
    obtain ⟨_, hn, hp⟩ := mem_restrict.mp hC
    obtain ⟨a, ha, rfl | rfl⟩ := small_side hSmall (restrict_subset hC) hn hp
    · rw [← hU] at ha hp
      exact mem_complete.mpr ⟨Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem (fun x : α => ({x} : Finset α)) ha))), hn, hp⟩
    · rw [← hU] at ha hn hp ⊢
      exact mem_complete.mpr ⟨Or.inr ⟨{a}, Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem (fun x : α => ({x} : Finset α)) ha)), rfl⟩, hn, hp⟩

private theorem scm_restriction (T : UnrootedBinaryTree α) {L R X : Finset α}
    (hX : X.Nonempty) (hInt : L ∩ R = X)
    (hOff : ∀ C ∈ edgeSplits T, Disjoint C X →
      (C ⊆ L ∨ Disjoint C L) ∧ (C ⊆ R ∨ Disjoint C R))
    (hFiber : ∀ D ∈ restrictSplits X (edgeSplits T),
      ∃ C ∈ edgeFiber X (edgeSplits T) D, ∃ E ∈ edgeFiber X (edgeSplits T) D,
        (∀ A ∈ edgeFiber X (edgeSplits T) D, C ⊆ A ∧ A ⊆ E) ∧
        (Disjoint (E \ C) L ∨ Disjoint (E \ C) R)) :
    (scm ⟨L, restrictSplits L (edgeSplits T)⟩ ⟨R, restrictSplits R (edgeSplits T)⟩).sides =
      restrictSplits (L ∪ R) (edgeSplits T) := by
  let F := edgeSplits T
  let U := L ∪ R
  have hL : X ⊆ L := hInt ▸ Finset.inter_subset_left
  have hR : X ⊆ R := hInt ▸ Finset.inter_subset_right
  have hLU : L ⊆ U := Finset.subset_union_left
  have hRU : R ⊆ U := Finset.subset_union_right
  have hXU := hL.trans hLU
  have hBack : restrictSplits X (restrictSplits L F) ∩ restrictSplits X (restrictSplits R F) =
      restrictSplits X F := by rw [restrict_twice hL, restrict_twice hR, Finset.inter_self]
  let joins := (restrictSplits X F).biUnion
    (mergeEdge ⟨L, restrictSplits L F⟩ ⟨R, restrictSplits R F⟩ X)
  let hanging := (restrictSplits L F ∪ restrictSplits R F).filter fun C => Disjoint C X
  let raw := U.image (fun a => {a}) ∪ hanging ∪ joins
  have hJoins {D : Finset α} (hD : D ∈ restrictSplits X F) :
      mergeEdge ⟨L, restrictSplits L F⟩ ⟨R, restrictSplits R F⟩ X D =
        (edgeFiber X F D).image (· ∩ U) := by
    obtain ⟨C, hC, E, hE, hb, hg⟩ := hFiber D hD
    exact mergeEdge_projection hL hR (mem_restrict.mp hD).2.1 (mem_restrict.mp hD).2.2 hC hE hb hg
  have hHang {P : Finset α} (hP : X ⊆ P) (hPU : P ⊆ U) {C : Finset α}
      (hC : C ∈ restrictSplits P F) (hdis : Disjoint C X)
      (hPlace : ∀ A ∈ F, Disjoint A X → A ⊆ P ∨ Disjoint A P) :
      C ∈ restrictSplits U F := by
    obtain ⟨⟨A, hA, rfl⟩, hn, _⟩ := mem_restrict.mp hC
    have hAX : Disjoint A X := by
      rw [Finset.disjoint_left] at hdis ⊢
      exact fun x hxA hxX => hdis (Finset.mem_inter.mpr ⟨hxA, hP hxX⟩) hxX
    rcases hPlace A hA hAX with hAP | hAP
    · have he := Finset.inter_eq_left.mpr hAP
      refine mem_restrict.mpr ⟨⟨A, hA, by rw [he, Finset.inter_eq_left.mpr (hAP.trans hPU)]⟩,
        hn, ?_⟩
      obtain ⟨x, hx⟩ := hX
      exact fun h => Finset.disjoint_left.mp hdis (h.symm ▸ hXU hx) hx
    · obtain ⟨x, hx⟩ := hn
      exact (Finset.disjoint_left.mp hAP (Finset.mem_inter.mp hx).1
        (Finset.mem_inter.mp hx).2).elim
  have hSound (C : Finset α) (hC : C ∈ raw) (hn : C.Nonempty) (hp : C ≠ U) :
      C ∈ restrictSplits U F := by
    simp only [raw, hanging, joins, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_biUnion] at hC
    rcases hC with (⟨a, ha, rfl⟩ | ⟨h | h, hd⟩) | ⟨D, hD, hc⟩
    · exact restrict_pendant T ha hp
    · exact hHang hL hLU h hd (fun A hA hd' => (hOff A hA hd').1)
    · exact hHang hR hRU h hd (fun A hA hd' => (hOff A hA hd').2)
    · rw [hJoins hD] at hc
      obtain ⟨A, ha, he⟩ := Finset.mem_image.mp hc
      exact mem_restrict.mpr ⟨⟨A, (mem_fiber.mp ha).1, he⟩, hn, hp⟩
  have hMake {C : Finset α} (hC : C ∈ restrictSplits U F) (hd : C ∩ X ≠ X) : C ∈ raw := by
    obtain ⟨⟨A, hA, rfl⟩, hn, hp⟩ := mem_restrict.mp hC
    rw [project_inter hXU] at hd
    by_cases hD : (A ∩ X).Nonempty
    · have hm : A ∩ X ∈ restrictSplits X F := mem_restrict.mpr ⟨⟨A, hA, rfl⟩, hD, hd⟩
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨A ∩ X, hm, ?_⟩
      rw [hJoins hm]
      exact Finset.mem_image_of_mem _ (mem_fiber.mpr ⟨hA, rfl⟩)
    have hAX : Disjoint A X := by
      rw [Finset.disjoint_left]
      exact fun x hx hy => hD ⟨x, Finset.mem_inter.mpr ⟨hx, hy⟩⟩
    have hAdd {P : Finset α} (hP : X ⊆ P) (hPU : P ⊆ U) (hAP : A ⊆ P)
        (hIn : restrictSplits P F ⊆ restrictSplits L F ∪ restrictSplits R F) : A ∩ U ∈ raw := by
      have he := Finset.inter_eq_left.mpr hAP
      rw [Finset.inter_eq_left.mpr (hAP.trans hPU)] at hn ⊢
      have hproper : A ≠ P := by
        obtain ⟨x, hx⟩ := hX
        exact fun h => Finset.disjoint_left.mp hAX (h.symm ▸ hP hx) hx
      have hm : A ∈ restrictSplits P F := mem_restrict.mpr ⟨⟨A, hA, he⟩, hn, hproper⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hIn hm, hAX⟩))
    rcases hOff A hA hAX with ⟨hl | hl, hr | hr⟩
    · exact hAdd hL hLU hl Finset.subset_union_left
    · exact hAdd hL hLU hl Finset.subset_union_left
    · exact hAdd hR hRU hr Finset.subset_union_right
    · obtain ⟨x, hx⟩ := hn
      obtain ⟨hxA, hxU⟩ := Finset.mem_inter.mp hx
      exact ((Finset.mem_union.mp hxU).elim (Finset.disjoint_left.mp hl hxA)
        (Finset.disjoint_left.mp hr hxA)).elim
  unfold scm
  dsimp only
  rw [hInt, hBack]
  change completeSides U raw = restrictSplits U F
  ext C
  constructor
  · intro hC
    obtain ⟨h | ⟨D, hD, rfl⟩, hn, hp⟩ := mem_complete.mp hC
    · exact hSound C h hn hp
    · apply restrict_compl T
      exact hSound D hD (by by_contra he; simp_all) (by rintro rfl; simp at hn)
  · intro hC
    obtain ⟨_, hn, hp⟩ := mem_restrict.mp hC
    refine mem_complete.mpr ⟨?_, hn, hp⟩
    by_cases hd : C ∩ X = X
    · have hCX : X ⊆ C := fun x hx => (Finset.mem_inter.mp (hd.symm ▸ hx)).1
      have hDis : Disjoint (U \ C) X := by
        rw [Finset.disjoint_left]
        exact fun x hx hxX => (Finset.mem_sdiff.mp hx).2 (hCX hxX)
      have hne : (U \ C) ∩ X ≠ X := by
        obtain ⟨x, hx⟩ := hX
        exact fun he => Finset.disjoint_left.mp hDis (Finset.mem_inter.mp (he.symm ▸ hx)).1 hx
      refine Or.inr ⟨U \ C, hMake (restrict_compl T hC) hne, ?_⟩
      ext x
      have hs := restrict_subset hC
      simp only [Finset.mem_sdiff]
      exact ⟨fun h => by by_contra hx; exact h.2 ⟨h.1, hx⟩, fun h => ⟨hs h, fun h' => h'.2 h⟩⟩
    · exact Or.inl (hMake hC hd)

end Merger

private theorem taxa_nonempty {α : Type} (T : UnrootedBinaryTree α) : Nonempty α := by
  let : Fintype α := Fintype.ofEquiv _ T.label.symm
  obtain ⟨v⟩ := T.isTree.connected.nonempty
  have hdeg : 0 < T.G.degree v := by
    by_cases h : T.G.degree v = 1
    · omega
    · have := T.degree_eq_three v h
      omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp
    (by rwa [SimpleGraph.card_neighborFinset_eq_degree] : 0 < (T.G.neighborFinset v).card)
  obtain ⟨x, _⟩ := side_nonempty T ((T.G.mem_neighborFinset v u).mp hu)
  exact ⟨x⟩

private theorem source_index {ι : Type} (p : MergePlan ι) : ∃ i, i ∈ p.sources := by
  induction p with
  | source i => exact ⟨i, Multiset.mem_singleton_self _⟩
  | merge p q hp _ =>
    obtain ⟨i, hi⟩ := hp
    exact ⟨i, Multiset.mem_add.mpr (Or.inl hi)⟩

private def planTaxa {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (S : ι → Finset α) (p : MergePlan ι) : Finset α :=
  p.sources.toFinset.biUnion S

private theorem mem_planTaxa {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {S : ι → Finset α} {p : MergePlan ι} {x : α} :
    x ∈ planTaxa S p ↔ ∃ i ∈ p.sources, x ∈ S i := by
  simp [planTaxa]

private theorem place_source_side {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {S : ι → Finset α} {X C : Finset α} (p : MergePlan ι)
    (hOverlap : ∀ i j, i ≠ j → S i ∩ S j ⊆ X)
    (hX : Disjoint C X) (hC : ∃ i, C ⊆ S i) :
    C ⊆ planTaxa S p ∨ Disjoint C (planTaxa S p) := by
  obtain ⟨i, hi⟩ := hC
  by_cases hm : i ∈ p.sources
  · exact Or.inl (fun x hx => mem_planTaxa.mpr ⟨i, hm, hi hx⟩)
  · right
    rw [Finset.disjoint_left]
    intro x hx hxp
    obtain ⟨j, hj, hxj⟩ := mem_planTaxa.mp hxp
    exact Finset.disjoint_left.mp hX hx (hOverlap i j (fun e => hm (e.symm ▸ hj))
      (Finset.mem_inter.mpr ⟨hi hx, hxj⟩))

-- The statement retains the decidable equality instance on source indices.
set_option linter.unusedDecidableInType false in
/-- Short-quartet coverage guarantees exact strict consensus merger recovery. The sources
are correct restrictions of a positively weighted unrooted binary target tree. Together they
cover all its taxa. Their private taxon sets are pairwise disjoint around a common core. Every
permissible choice of nearest leaves is covered. For every binary merging plan using each source
exactly once, the resulting split system is that of a binary tree label-preservingly isomorphic
to the target, equivalently at Robinson–Foulds distance zero from it.

Sources: S. Nelesen, K. Liu, L.-S. Wang, C. R. Linder and T. Warnow,
"DACTAL: divide-and-conquer trees (almost) without alignments", Bioinformatics 28 (2012),
i274–i282, Section 2.1, Theorem 1, and Section 2.2,
https://doi.org/10.1093/bioinformatics/bts218;
P. L. Erdős, M. A. Steel, L. A. Székely and T. J. Warnow,
"A few logs suffice to build (almost) all trees (I)", Random Structures & Algorithms 14
(1999), 153–184. -/
public theorem scm_exact_of_shortQuartet_coverage
    (α ι : Type) [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (T : UnrootedBinaryTree α) (w : Sym2 T.V → ℝ)
    (hWeights : ∀ e ∈ T.G.edgeSet, 0 < w e)
    (S A : ι → Finset α) (X : Finset α)
    (t : (i : ι) → UnrootedBinaryTree {a // a ∈ S i})
    (hTaxa : Finset.univ.biUnion S = Finset.univ)
    (hCore : ∀ i, S i = A i ∪ X)
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hCorrect : ∀ i, (sourceTopology (S i) (t i)).sides = restrictSplits (S i) (edgeSplits T))
    (hCoverage : ∀ a : Fin 4 → α, IsShortQuartet T w a → ∃ i, ∀ j, a j ∈ S i) :
    ∀ p : MergePlan ι, p.sources = Finset.univ.val →
      ∃ R : UnrootedBinaryTree α,
        (p.run (fun i => sourceTopology (S i) (t i))).sides = edgeSplits R ∧
        R.Iso T ∧ ∀ a, rfDist a R T = 0
    := by
  have hAll (x : α) : ∃ i, x ∈ S i := by
    have hx : x ∈ Finset.univ.biUnion S := hTaxa.symm ▸ Finset.mem_univ x
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact ⟨i, hi⟩
  have hXsub (i : ι) : X ⊆ S i := hCore i ▸ Finset.subset_union_right
  have hOverlap (i j : ι) (hij : i ≠ j) : S i ∩ S j ⊆ X := by
    intro x hx
    rw [Finset.mem_inter, hCore i, hCore j, Finset.mem_union, Finset.mem_union] at hx
    by_contra hn
    exact Finset.disjoint_left.mp (hDisjoint i j hij) (hx.1.resolve_right hn)
      (hx.2.resolve_right hn)
  have hSnonempty (i : ι) : (S i).Nonempty := by
    obtain ⟨x⟩ := taxa_nonempty (t i)
    exact ⟨x.val, x.property⟩
  have hCoreNonempty (hBig : 3 < Fintype.card α) {i j : ι} (hij : i ≠ j) : X.Nonempty := by
    by_contra hn
    have hEmpty : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    obtain ⟨k, hk⟩ := full_source_of_empty_core T S X w hWeights hCoverage hAll hOverlap hBig hEmpty
    have hOnly (n : ι) : n = k := by
      by_contra hnk
      obtain ⟨x, hx⟩ := hSnonempty n
      have h := hOverlap n k hnk (Finset.mem_inter.mpr ⟨hx, hk.symm ▸ Finset.mem_univ x⟩)
      simp [hEmpty] at h
    exact hij ((hOnly i).trans (hOnly j).symm)
  have hRun (p : MergePlan ι) (hn : p.sources.Nodup) :
      p.run (fun i => sourceTopology (S i) (t i)) =
        ⟨planTaxa S p, restrictSplits (planTaxa S p) (edgeSplits T)⟩ := by
    induction p with
    | source i =>
      have hp : planTaxa S (.source i) = S i := by simp [planTaxa, MergePlan.sources]
      rw [hp, MergePlan.run]
      change SplitTopology.mk (S i) (sourceTopology (S i) (t i)).sides = _
      rw [hCorrect]
    | merge p q ihp ihq =>
      have hn' : (p.sources + q.sources).Nodup := hn
      have hnodupP := (Multiset.nodup_add.mp hn').1
      have hnodupQ := (Multiset.nodup_add.mp hn').2.1
      have hdis := Multiset.disjoint_of_nodup_add hn'
      have hne {i j : ι} (hi : i ∈ p.sources) (hj : j ∈ q.sources) : i ≠ j := by
        rintro rfl
        exact Multiset.disjoint_left.mp hdis hi hj
      let L := planTaxa S p
      let R := planTaxa S q
      have hUnion : planTaxa S (.merge p q) = L ∪ R := by
        simp only [planTaxa, MergePlan.sources, L, R, Multiset.toFinset_add]
        exact Finset.union_biUnion
      rw [MergePlan.run, ihp hnodupP, ihq hnodupQ, hUnion]
      change SplitTopology.mk (L ∪ R)
        (scm ⟨L, restrictSplits L (edgeSplits T)⟩ ⟨R, restrictSplits R (edgeSplits T)⟩).sides =
          SplitTopology.mk (L ∪ R) (restrictSplits (L ∪ R) (edgeSplits T))
      congr 1
      by_cases hBig : 3 < Fintype.card α
      · obtain ⟨i, hi⟩ := source_index p
        obtain ⟨j, hj⟩ := source_index q
        have hX := hCoreNonempty hBig (hne hi hj)
        have hInt : L ∩ R = X := by
          apply Finset.Subset.antisymm
          · intro x hx
            obtain ⟨hxL, hxR⟩ := Finset.mem_inter.mp hx
            obtain ⟨a, ha, hxa⟩ := mem_planTaxa.mp hxL
            obtain ⟨b, hb, hxb⟩ := mem_planTaxa.mp hxR
            exact hOverlap a b (hne ha hb) (Finset.mem_inter.mpr ⟨hxa, hxb⟩)
          · exact fun x hx => Finset.mem_inter.mpr ⟨mem_planTaxa.mpr ⟨i, hi, hXsub i hx⟩,
              mem_planTaxa.mpr ⟨j, hj, hXsub j hx⟩⟩
        apply scm_restriction T hX hInt
        · intro C hC hd
          obtain ⟨u, v, huv, rfl⟩ := (mem_splits T).mp hC
          have hs := off_core_side T S X w hWeights hCoverage hAll hOverlap hBig huv hd
          exact ⟨place_source_side p hOverlap hd hs, place_source_side q hOverlap hd hs⟩
        · intro D hD
          obtain ⟨⟨C, hC, he⟩, hn, hp⟩ := mem_restrict.mp hD
          obtain ⟨E₀, h₀, E₁, h₁, hb, hs⟩ := fiber_extremes T S X w hWeights hCoverage hAll hOverlap
            hn hp ⟨C, mem_fiber.mpr ⟨hC, he⟩⟩
          have hd :=
            diff_disjoint_of_inter_eq X ((mem_fiber.mp h₀).2.trans (mem_fiber.mp h₁).2.symm)
          refine ⟨E₀, h₀, E₁, h₁, hb, ?_⟩
          rcases place_source_side p hOverlap hd hs with hL | hL
          · right
            rw [Finset.disjoint_left]
            exact fun x hx hxR => Finset.disjoint_left.mp hd hx
              (hInt ▸ Finset.mem_inter.mpr ⟨hL hx, hxR⟩)
          · exact Or.inl hL
      · apply scm_small T
        have := Finset.card_le_univ (L ∪ R)
        omega
  intro p hp
  have hpt : planTaxa S p = Finset.univ := by
    rw [planTaxa, hp, Finset.val_toFinset, hTaxa]
  have hre : restrictSplits Finset.univ (edgeSplits T) = edgeSplits T := by
    ext C
    simp only [mem_restrict, Finset.inter_univ, exists_eq_right]
    exact ⟨And.left, fun h => ⟨h, splits_proper T h⟩⟩
  refine ⟨T, ?_, ⟨SimpleGraph.Iso.refl, fun _ => rfl⟩, fun a => rfDist_self a T⟩
  rw [hRun p (hp.symm ▸ Finset.univ.nodup), hpt, hre]

end WantedExt.Biology.ShortQuartetSCMWanted
