/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Nat.Fib.Basic
public import MathlibExt.Combinatorics.Enumerative.PlaneTreeAddress

/-!
# Counting transmission trees compatible with a phylogeny

Let `T` be a rooted binary tree (`BinaryTree Unit`, whose tips are its `nil` leaves), with its nodes
addressed by their paths from the root (`nodeAddrs T`, tips `leafAddrs T`). A partition of the
nodes is admissible when each part contains exactly one tip and induces a connected subgraph of
`T`; `𝒫(T)` is the set of admissible partitions. Under complete sampling, one sample per host and a
complete bottleneck at transmission, an admissible partition is read as a transmission tree
compatible with the phylogeny `T`, the part of a host being the set of lineages present in that
host (Hall and Colijn 2019, following Hall, Woolhouse and Rambaut 2015). The tree `T*` is `T` with
one extra tip attached to its root by a new edge, and `𝒫(T*)` is defined in the same way.

## Main definitions

* `admissiblePartitions V τ`: the admissible partitions of a set `V` of addresses with tips `τ`.
* `plantedNodes T`, `plantedTips T`: the nodes and the tips of `T*`.
* `IsCaterpillar T`: every internal node of `T` has a tip as one of its children.
* `addrGraph`: the infinite rooted binary tree on addresses.
* `postorderCounts T`: a postorder recursion in `TimeM ℕ` giving two numbers at each node, whose
  cost counts arithmetic operations (three products and two sums at each internal node).

## Main result

* `card_admissiblePartitions_formulas`: a single tip has `|𝒫(T)| = |𝒫(T*)| = 1`; a tree with left
  and right subtrees `l` and `r` has `|𝒫(T)| = |𝒫(l)| |𝒫(r*)| + |𝒫(r)| |𝒫(l*)|` and
  `|𝒫(T*)| = |𝒫(T)| + |𝒫(l*)| |𝒫(r*)|` (Propositions 1 and 2); `postorderCounts` returns both
  counts, at a cost of exactly `5 (n - 1)` arithmetic operations on a tree with `n` tips; a
  caterpillar with `n ≥ 1` tips has `|𝒫(T)| = F_{2n-1}` and `|𝒫(T*)| = F_{2n}` (Proposition 3),
  so `4181` admissible partitions for `n = 10`. Its clauses are also stated separately:
  `card_admissiblePartitions_nil`, `card_admissiblePartitions_plantedNil`,
  `card_admissiblePartitions_node`, `card_admissiblePartitions_plantedNode`,
  `ret_postorderCounts`, `time_postorderCounts` and `card_admissiblePartitions_caterpillar`.

## Proof sketch

An admissible partition is the same as its tip labeling, which sends each node to the tip of its
part. On a rooted tree the fibers of a labeling are connected exactly when the label of each node
either is a tip below the node or is the label of its parent, and a label below a child of a node
is also the child's label. Splitting a labeling at the root, according to where the root's label
comes from, gives the two recursions; Proposition 3 follows by induction.

## References

* M. D. Hall and C. Colijn, *Transmission trees on a known pathogen phylogeny: enumeration and
  sampling*, Molecular Biology and Evolution 36(6) (2019), 1333–1343, section "Enumeration of
  Possible Transmission Trees", Propositions 1–3. https://doi.org/10.1093/molbev/msz058
* M. Hall, M. Woolhouse and A. Rambaut, *Epidemic reconstruction in a phylogenetics framework:
  transmission trees as partitions of the node set*, PLoS Computational Biology 11(12) (2015),
  e1004613.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.TransmissionTrees

open Finset MathlibExt.Biology.PopulationGenetics.CoalescentHistories Cslib.Algorithms.Lean

/-- **The infinite rooted binary tree on addresses.** This is the simple graph on lists of booleans
in which two lists are adjacent exactly when one of them is the other with one boolean appended.
Read as addresses of nodes (paths from the root, `false` for a step to the left child and `true`
for a step to the right child), `p ++ [false]` and `p ++ [true]` are the children of `p`.

Source: original to this formalization, which addresses the nodes of rooted binary trees as
`nodeAddrs` does; M. D. Hall and C. Colijn (2019), section "New Approaches", take the subtree at a
node `u` to consist of `u`, all its descendants and the edges between them. -/
def addrGraph : SimpleGraph (List Bool) :=
  SimpleGraph.fromRel fun p q => ∃ b, q = p ++ [b]

theorem addrGraph_adj {p q : List Bool} :
    addrGraph.Adj p q ↔ (∃ b, q = p ++ [b]) ∨ ∃ b, p = q ++ [b] := by
  simp only [addrGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rcases h with ⟨b, hb⟩ | ⟨b, hb⟩ <;> simpa using congrArg List.length hb

/-- **Admissible partitions of the nodes of a tree.** The nodes of a rooted binary tree `T` are
addressed by their paths from the root (`nodeAddrs T`), lists of steps (`false` to the left child,
`true` to the right child), and each edge of `T` joins a node `p` to a child `p ++ [false]` or
`p ++ [true]`; `addrGraph` joins every address to these two children. For a finite set `V` of
addresses (the nodes) and a set `τ` of addresses (the tips), this is the finite set of partitions
of `V` in which every part contains exactly one element of `τ` and induces a connected subgraph of
`addrGraph`.

Source: M. D. Hall and C. Colijn (2019), section "New Approaches", which defines the admissible
partitions of the node set of a phylogeny with one sampled tip per host: each part holds the tip of
one host and induces a connected subgraph. -/
noncomputable def admissiblePartitions (V τ : Finset (List Bool)) : Finset (Finpartition V) := by
  classical
  exact {P | ∀ s ∈ P.parts, #(s ∩ τ) = 1 ∧ (addrGraph.induce (s : Set (List Bool))).Connected}

theorem mem_admissiblePartitions {V τ : Finset (List Bool)} {P : Finpartition V} :
    P ∈ admissiblePartitions V τ ↔
      ∀ s ∈ P.parts, #(s ∩ τ) = 1 ∧ (addrGraph.induce (s : Set (List Bool))).Connected := by
  classical
  simp [admissiblePartitions]

/-! ### Labelings -/

-- A tip labeling: each node is mapped to the tip of its part.
private structure IsLabeling (V τ : Finset (List Bool)) (f : List Bool → List Bool) : Prop where
  mem : ∀ v ∈ V, f v ∈ τ
  tip : ∀ t ∈ τ, f t = t
  conn : ∀ t ∈ τ, (addrGraph.induce {v | v ∈ V ∧ f v = t}).Connected
  out : ∀ v ∉ V, f v = v

section Labeling

variable {V τ : Finset (List Bool)}

open Classical in
/-- The tip in the part containing `v`, or `v` if that part has no unique tip. -/
noncomputable def tipOf (P : Finpartition V) (τ : Finset (List Bool)) (v : List Bool) :
    List Bool :=
  if h : ∃ a, P.part v ∩ τ = {a} then h.choose else v

private theorem tipOf_spec {P : Finpartition V} (hP : P ∈ admissiblePartitions V τ) {v : List Bool}
    (hv : v ∈ V) : P.part v ∩ τ = {tipOf P τ v} := by
  have h1 := ((mem_admissiblePartitions.1 hP) _ (P.part_mem.2 hv)).1
  have h : ∃ a, P.part v ∩ τ = {a} := Finset.card_eq_one.1 h1
  unfold tipOf
  split
  · next h' => exact h'.choose_spec
  · exact absurd h ‹_›

private theorem tipOf_mem {P : Finpartition V} (hP : P ∈ admissiblePartitions V τ)
    {v : List Bool} (hv : v ∈ V) : tipOf P τ v ∈ P.part v ∧ tipOf P τ v ∈ τ := by
  have hm : tipOf P τ v ∈ P.part v ∩ τ := by rw [tipOf_spec hP hv]; exact mem_singleton_self _
  exact Finset.mem_inter.1 hm

private theorem tipOf_eq_iff {P : Finpartition V} (hP : P ∈ admissiblePartitions V τ)
    {v w : List Bool} (hv : v ∈ V) (hw : w ∈ V) : tipOf P τ v = tipOf P τ w ↔ w ∈ P.part v := by
  constructor
  · intro h
    have h1 := (tipOf_mem hP hv).1
    have h2 := (tipOf_mem hP hw).1
    rw [h] at h1
    have e1 := P.part_eq_of_mem (P.part_mem.2 hv) h1
    have e2 := P.part_eq_of_mem (P.part_mem.2 hw) h2
    rw [← e1, e2]
    exact P.mem_part hw
  · intro h
    have e : P.part w = P.part v := P.part_eq_of_mem (P.part_mem.2 hv) h
    have := tipOf_spec hP hw
    rw [e, tipOf_spec hP hv] at this
    exact Finset.singleton_injective this

private theorem tipOf_tip {P : Finpartition V} (hP : P ∈ admissiblePartitions V τ)
    {t : List Bool} (ht : t ∈ V) (htτ : t ∈ τ) : tipOf P τ t = t := by
  have h : t ∈ P.part t ∩ τ := Finset.mem_inter.2 ⟨P.mem_part ht, htτ⟩
  rw [tipOf_spec hP ht] at h
  exact (Finset.mem_singleton.1 h).symm

open Classical in
/-- Label each node of an admissible partition by the unique tip of its part. Addresses
outside the node set are fixed. -/
noncomputable def labelOf (P : Finpartition V) (τ : Finset (List Bool)) :
    List Bool → List Bool :=
  fun v => if v ∈ V then tipOf P τ v else v

private theorem labelOf_of_mem {P : Finpartition V} {v : List Bool} (hv : v ∈ V) :
    labelOf P τ v = tipOf P τ v := by
  simp [labelOf, hv]

/-- For an admissible partition `P`, the nodes of `V` with the same label as a node `v ∈ V` form
the part of `P` containing `v`. -/
private theorem filter_labelOf_eq_part {P : Finpartition V} (hP : P ∈ admissiblePartitions V τ)
    {v : List Bool} (hv : v ∈ V) :
    ({w ∈ V | labelOf P τ w = labelOf P τ v} : Finset (List Bool)) = P.part v := by
  ext w
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hw, h⟩
    rw [labelOf_of_mem hw, labelOf_of_mem hv] at h
    exact (tipOf_eq_iff hP hv hw).1 h.symm
  · intro hw
    have hwV : w ∈ V := P.part_subset v hw
    refine ⟨hwV, ?_⟩
    rw [labelOf_of_mem hwV, labelOf_of_mem hv]
    exact ((tipOf_eq_iff hP hv hwV).2 hw).symm

private theorem isLabeling_labelOf (hτ : τ ⊆ V) {P : Finpartition V}
    (hP : P ∈ admissiblePartitions V τ) : IsLabeling V τ (labelOf P τ) where
  mem v hv := by rw [labelOf_of_mem hv]; exact (tipOf_mem hP hv).2
  tip t ht := by rw [labelOf_of_mem (hτ ht)]; exact tipOf_tip hP (hτ ht) ht
  conn t ht := by
    have hset : {v | v ∈ V ∧ labelOf P τ v = t} = ((P.part t : Finset (List Bool)) :
        Set (List Bool)) := by
      rw [← filter_labelOf_eq_part hP (hτ ht), labelOf_of_mem (hτ ht), tipOf_tip hP (hτ ht) ht]
      ext v
      simp
    rw [hset]
    exact ((mem_admissiblePartitions.1 hP) _ (P.part_mem.2 (hτ ht))).2
  out v hv := by simp [labelOf, hv]

open Classical in
/-- Partition `V` by equality of labels. -/
noncomputable def ofLabeling (V : Finset (List Bool)) (f : List Bool → List Bool) :
    Finpartition V :=
  Finpartition.ofSetSetoid (Setoid.ker f) V

private theorem part_ofLabeling {f : List Bool → List Bool} {v : List Bool} (hv : v ∈ V) :
    (ofLabeling V f).part v = {w ∈ V | f w = f v} := by
  classical
  ext w
  rw [ofLabeling, Finpartition.mem_part_ofSetSetoid_iff_rel, Finset.mem_filter]
  change v ∈ V ∧ w ∈ V ∧ f v = f w ↔ w ∈ V ∧ f w = f v
  constructor
  · rintro ⟨-, hw, h⟩
    exact ⟨hw, by simpa using h.symm⟩
  · rintro ⟨hw, h⟩
    exact ⟨hv, hw, by simpa using h.symm⟩

private theorem ofLabeling_mem (hτ : τ ⊆ V) {f : List Bool → List Bool} (hf : IsLabeling V τ f) :
    ofLabeling V f ∈ admissiblePartitions V τ := by
  classical
  rw [mem_admissiblePartitions]
  intro s hs
  obtain ⟨v, hv, rfl⟩ := (ofLabeling V f).part_surjOn hs
  rw [part_ofLabeling hv]
  constructor
  · rw [Finset.card_eq_one]
    refine ⟨f v, ?_⟩
    ext t
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨-, htv⟩, ht⟩
      rw [← htv, hf.tip t ht]
    · rintro rfl
      exact ⟨⟨hτ (hf.mem v hv), hf.tip _ (hf.mem v hv)⟩, hf.mem v hv⟩
  · have hset : (({w ∈ V | f w = f v} : Finset (List Bool)) : Set (List Bool)) =
        {w | w ∈ V ∧ f w = f v} := by
      ext w; simp
    rw [hset]
    exact hf.conn _ (hf.mem v hv)

-- Admissible partitions correspond to tip labelings.
private noncomputable def labelingEquiv (hτ : τ ⊆ V) :
    {P // P ∈ admissiblePartitions V τ} ≃ {f // IsLabeling V τ f} where
  toFun P := ⟨labelOf P.1 τ, isLabeling_labelOf hτ P.2⟩
  invFun f := ⟨ofLabeling V f.1, ofLabeling_mem hτ f.2⟩
  left_inv P := by
    obtain ⟨P, hP⟩ := P
    apply Subtype.ext
    apply Finpartition.ext
    ext s
    constructor
    · intro hs
      obtain ⟨v, hv, rfl⟩ := (ofLabeling V (labelOf P τ)).part_surjOn hs
      rw [part_ofLabeling hv, filter_labelOf_eq_part hP hv]
      exact P.part_mem.2 hv
    · intro hs
      obtain ⟨v, hv, rfl⟩ := P.part_surjOn hs
      have hv' : v ∈ V := hv
      rw [← filter_labelOf_eq_part hP hv', ← part_ofLabeling hv']
      exact (ofLabeling V (labelOf P τ)).part_mem.2 hv'
  right_inv f := by
    obtain ⟨f, hf⟩ := f
    apply Subtype.ext
    funext v
    by_cases hv : v ∈ V
    · simp only
      rw [labelOf_of_mem hv]
      have h := tipOf_spec (ofLabeling_mem hτ hf) hv
      rw [part_ofLabeling hv] at h
      have hfv : f v ∈ ({w ∈ V | f w = f v} : Finset (List Bool)) ∩ τ := by
        simp only [Finset.mem_inter, Finset.mem_filter]
        exact ⟨⟨hτ (hf.mem v hv), hf.tip _ (hf.mem v hv)⟩, hf.mem v hv⟩
      rw [h] at hfv
      exact (Finset.mem_singleton.1 hfv).symm
    · simp [labelOf, hv, hf.out v hv]

private theorem card_admissiblePartitions_eq_natCard (hτ : τ ⊆ V) :
    #(admissiblePartitions V τ) = Nat.card {f // IsLabeling V τ f} := by
  rw [← Nat.card_congr (labelingEquiv hτ), Nat.card_eq_fintype_card, Fintype.card_coe]

end Labeling

/-! ### Connected sets of addresses -/

-- An edge of `addrGraph` leaves the subtree at `v` only through `v` and its parent.
private theorem crossing {a c v : List Bool} (h : addrGraph.Adj a c) (ha : v <+: a)
    (hc : ¬ v <+: c) : a = v ∧ c = v.dropLast := by
  rcases addrGraph_adj.1 h with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact absurd (ha.trans (List.prefix_append _ _)) hc
  · rcases List.prefix_concat_iff.1 ha with h' | h'
    · subst h'; simp
    · exact absurd h' hc

private theorem walk_crossing {a b v : List Bool} (p : addrGraph.Walk a b) (ha : v <+: a)
    (hb : ¬ v <+: b) : v ∈ p.support ∧ v.dropLast ∈ p.support := by
  induction p with
  | nil => exact absurd ha hb
  | @cons a c b h p ih =>
    by_cases hc : v <+: c
    · obtain ⟨h1, h2⟩ := ih hc hb
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
    · obtain ⟨rfl, rfl⟩ := crossing h ha hc
      exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ p.start_mem_support⟩

private theorem mem_of_mem_support {F : Set (List Bool)} {x y : F}
    (p : (addrGraph.induce F).Walk x y) {z : List Bool}
    (hz : z ∈ (p.map (SimpleGraph.Embedding.induce F).toHom).support) : z ∈ F := by
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
  obtain ⟨z', -, rfl⟩ := hz
  exact z'.2

-- A set of addresses closed under taking prefixes: the node set of a rooted tree whose root has
-- the empty address.
private def PrefixClosed (V : Finset (List Bool)) : Prop := ∀ v ∈ V, ∀ u, u <+: v → u ∈ V

/-- Local constraints on a labeling by tips. Each label is below the node or inherited
from its parent, and a child on the path to the parent's tip must inherit its label. Tips
and addresses outside `V` are fixed. -/
structure IsLocalLabeling (ρ : List Bool) (V τ : Finset (List Bool))
    (f : List Bool → List Bool) : Prop where
  mem : ∀ v ∈ V, f v ∈ τ
  tip : ∀ t ∈ τ, f t = t
  up : ∀ v ∈ V, v <+: f v ∨ (v ≠ ρ ∧ f v = f v.dropLast)
  down : ∀ v ∈ V, v ≠ ρ → v <+: f v.dropLast → f v = f v.dropLast
  out : ∀ v ∉ V, f v = v

private theorem not_prefix_dropLast {v : List Bool} (hv : v ≠ []) : ¬ v <+: v.dropLast := by
  intro h
  have := h.length_le
  rw [List.length_dropLast] at this
  have : 0 < v.length := List.length_pos_iff.2 hv
  omega

private theorem isLabeling_iff_isLocalLabeling {V τ : Finset (List Bool)} (hV : PrefixClosed V)
    (hτ : τ ⊆ V) {f : List Bool → List Bool} : IsLabeling V τ f ↔ IsLocalLabeling [] V τ f := by
  constructor
  · intro hf
    refine ⟨hf.mem, hf.tip, ?_, ?_, hf.out⟩
    · intro v hv
      by_cases hvt : v <+: f v
      · exact Or.inl hvt
      · right
        have htτ : f v ∈ τ := hf.mem v hv
        have hvF : v ∈ {w | w ∈ V ∧ f w = f v} := ⟨hv, rfl⟩
        have htF : f v ∈ {w | w ∈ V ∧ f w = f v} := ⟨hτ htτ, hf.tip _ htτ⟩
        obtain ⟨p⟩ := (hf.conn _ htτ).preconnected ⟨v, hvF⟩ ⟨f v, htF⟩
        have hv0 : v ≠ [] := by rintro rfl; exact hvt List.nil_prefix
        obtain ⟨-, hu⟩ := walk_crossing (p.map (SimpleGraph.Embedding.induce _).toHom)
          (List.prefix_refl v) hvt
        exact ⟨hv0, (mem_of_mem_support p hu).2.symm⟩
    · intro v hv hv0 hvt
      have huV : v.dropLast ∈ V := hV v hv _ (List.dropLast_prefix v)
      have htτ : f v.dropLast ∈ τ := hf.mem _ huV
      have huF : v.dropLast ∈ {w | w ∈ V ∧ f w = f v.dropLast} := ⟨huV, rfl⟩
      have htF : f v.dropLast ∈ {w | w ∈ V ∧ f w = f v.dropLast} := ⟨hτ htτ, hf.tip _ htτ⟩
      obtain ⟨p⟩ := (hf.conn _ htτ).preconnected ⟨v.dropLast, huF⟩ ⟨_, htF⟩
      obtain ⟨hv', -⟩ := walk_crossing (p.reverse.map (SimpleGraph.Embedding.induce _).toHom)
        hvt (not_prefix_dropLast hv0)
      exact (mem_of_mem_support p.reverse hv').2
  · intro hf
    refine ⟨hf.mem, hf.tip, ?_, hf.out⟩
    intro t htτ
    have htF : t ∈ {w | w ∈ V ∧ f w = t} := ⟨hτ htτ, hf.tip t htτ⟩
    have hdown : ∀ (r v : List Bool) (hv : v ∈ {w | w ∈ V ∧ f w = t}), v ++ r = t →
        (addrGraph.induce {w | w ∈ V ∧ f w = t}).Reachable ⟨v, hv⟩ ⟨t, htF⟩ := by
      intro r
      induction r with
      | nil =>
        intro v hv h
        obtain rfl : v = t := by simpa using h
        exact SimpleGraph.Reachable.refl _
      | cons x r ih =>
        intro v hv h
        have hwt : (v ++ [x]) ++ r = t := by simpa using h
        have hwV : v ++ [x] ∈ V := hV t (hτ htτ) _ ⟨r, hwt⟩
        have hfw : f (v ++ [x]) = t := by
          have := hf.down _ hwV (by simp) (by
            rw [List.dropLast_concat, hv.2]; exact ⟨r, hwt⟩)
          rw [this, List.dropLast_concat, hv.2]
        have hwF : v ++ [x] ∈ {w | w ∈ V ∧ f w = t} := ⟨hwV, hfw⟩
        have hadj : (addrGraph.induce {w | w ∈ V ∧ f w = t}).Adj ⟨v, hv⟩ ⟨v ++ [x], hwF⟩ :=
          addrGraph_adj.2 (Or.inl ⟨x, rfl⟩)
        exact hadj.reachable.trans (ih _ hwF hwt)
    have hup : ∀ (n : ℕ) (v : List Bool) (hv : v ∈ {w | w ∈ V ∧ f w = t}), v.length = n →
        (addrGraph.induce {w | w ∈ V ∧ f w = t}).Reachable ⟨v, hv⟩ ⟨t, htF⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro v hv hn
        rcases hf.up v hv.1 with h | ⟨hv0, h⟩
        · rw [hv.2] at h
          obtain ⟨r, hr⟩ := h
          exact hdown r v hv hr
        · have huV : v.dropLast ∈ V := hV v hv.1 _ (List.dropLast_prefix v)
          have huF : v.dropLast ∈ {w | w ∈ V ∧ f w = t} := ⟨huV, by rw [← h, hv.2]⟩
          have hadj : (addrGraph.induce {w | w ∈ V ∧ f w = t}).Adj ⟨v, hv⟩ ⟨v.dropLast, huF⟩ :=
            addrGraph_adj.2 (Or.inr ⟨v.getLast hv0, (List.dropLast_append_getLast hv0).symm⟩)
          have hlt : v.dropLast.length < n := by
            rw [List.length_dropLast, ← hn]
            have : 0 < v.length := List.length_pos_iff.2 hv0
            omega
          exact hadj.reachable.trans (ih _ hlt _ huF rfl)
    have : Nonempty {w | w ∈ V ∧ f w = t} := ⟨⟨t, htF⟩⟩
    exact ⟨fun x y => (hup _ x.1 x.2 rfl).trans (hup _ y.1 y.2 rfl).symm⟩


/-! ### Moving labelings -/

section Transport

variable {φ : List Bool → List Bool} {ρ : List Bool} {V τ : Finset (List Bool)}

open Classical in
-- Push a labeling forward along an injective map of addresses.
private noncomputable def push (φ : List Bool → List Bool) (V : Finset (List Bool))
    (f : List Bool → List Bool) : List Bool → List Bool :=
  fun p => if p ∈ V.image φ then φ (f (Function.invFun φ p)) else p

open Classical in
-- Pull a labeling back along an injective map of addresses.
private noncomputable def pull (φ : List Bool → List Bool) (V : Finset (List Bool))
    (g : List Bool → List Bool) : List Bool → List Bool :=
  fun v => if v ∈ V then Function.invFun φ (g (φ v)) else v

-- The hypotheses under which `φ` moves rooted local labelings.
private structure Movable (φ : List Bool → List Bool) (ρ : List Bool) (V τ : Finset (List Bool)) :
    Prop where
  inj : Function.Injective φ
  sub : τ ⊆ V
  closed : ∀ v ∈ V, v ≠ ρ → v.dropLast ∈ V
  pre : ∀ u ∈ V, ∀ v ∈ V, φ u <+: φ v ↔ u <+: v
  drop : ∀ v ∈ V, v ≠ ρ → φ v.dropLast = (φ v).dropLast

private theorem push_apply (hφ : Movable φ ρ V τ) (f : List Bool → List Bool) {v : List Bool}
    (hv : v ∈ V) : push φ V f (φ v) = φ (f v) := by
  have : φ v ∈ V.image φ := Finset.mem_image_of_mem φ hv
  simp only [push, this, ite_true, Function.leftInverse_invFun hφ.inj v]

private theorem pull_apply (hφ : Movable φ ρ V τ) {g : List Bool → List Bool} {v : List Bool}
    (hv : v ∈ V) {t : List Bool} (ht : g (φ v) = φ t) : pull φ V g v = t := by
  simp only [pull, hv, ite_true, ht, Function.leftInverse_invFun hφ.inj t]

private theorem isLocalLabeling_push (hφ : Movable φ ρ V τ) {f : List Bool → List Bool}
    (hf : IsLocalLabeling ρ V τ f) :
    IsLocalLabeling (φ ρ) (V.image φ) (τ.image φ) (push φ V f) where
  mem p hp := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
    rw [push_apply hφ f hv]
    exact Finset.mem_image_of_mem φ (hf.mem v hv)
  tip p hp := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hp
    rw [push_apply hφ f (hφ.sub ht), hf.tip t ht]
  up p hp := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
    rw [push_apply hφ f hv]
    rcases hf.up v hv with h | ⟨h0, h⟩
    · exact Or.inl ((hφ.pre v hv _ (hφ.sub (hf.mem v hv))).2 h)
    · refine Or.inr ⟨fun e => h0 (hφ.inj e), ?_⟩
      rw [← hφ.drop v hv h0, push_apply hφ f (hφ.closed v hv h0), h]
  down p hp h0 h := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
    have h0' : v ≠ ρ := fun e => h0 (e ▸ rfl)
    have hu := hφ.closed v hv h0'
    rw [← hφ.drop v hv h0', push_apply hφ f hu] at h ⊢
    rw [push_apply hφ f hv,
      hf.down v hv h0' ((hφ.pre v hv _ (hφ.sub (hf.mem _ hu))).1 h)]
  out p hp := by simp [push, hp]

private theorem isLocalLabeling_pull (hφ : Movable φ ρ V τ) {g : List Bool → List Bool}
    (hg : IsLocalLabeling (φ ρ) (V.image φ) (τ.image φ) g) :
    IsLocalLabeling ρ V τ (pull φ V g) := by
  have key : ∀ v ∈ V, ∃ t ∈ τ, g (φ v) = φ t := fun v hv => by
    obtain ⟨t, ht, e⟩ := Finset.mem_image.1 (hg.mem _ (Finset.mem_image_of_mem φ hv))
    exact ⟨t, ht, e.symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨t, ht, e⟩ := key v hv
    rw [pull_apply hφ hv e]; exact ht
  · intro t ht
    exact pull_apply hφ (hφ.sub ht) (hg.tip _ (Finset.mem_image_of_mem φ ht))
  · intro v hv
    obtain ⟨t, ht, e⟩ := key v hv
    rw [pull_apply hφ hv e]
    rcases hg.up _ (Finset.mem_image_of_mem φ hv) with h | ⟨h0, h⟩
    · rw [e] at h
      exact Or.inl ((hφ.pre v hv t (hφ.sub ht)).1 h)
    · have h0' : v ≠ ρ := fun e' => h0 (e' ▸ rfl)
      refine Or.inr ⟨h0', ?_⟩
      have hu := hφ.closed v hv h0'
      obtain ⟨t', ht', e'⟩ := key _ hu
      rw [pull_apply hφ hu e']
      rw [e, ← hφ.drop v hv h0', e'] at h
      exact hφ.inj h
  · intro v hv h0 h
    have hu := hφ.closed v hv h0
    obtain ⟨t, ht, e⟩ := key v hv
    obtain ⟨t', ht', e'⟩ := key _ hu
    rw [pull_apply hφ hu e'] at h ⊢
    rw [pull_apply hφ hv e]
    have h1 : φ v <+: g (φ v).dropLast := by
      rw [← hφ.drop v hv h0, e']; exact (hφ.pre v hv t' (hφ.sub ht')).2 h
    have := hg.down _ (Finset.mem_image_of_mem φ hv) (fun e'' => h0 (hφ.inj e'')) h1
    rw [e, ← hφ.drop v hv h0, e'] at this
    exact hφ.inj this
  · intro v hv; simp [pull, hv]

-- Moving labelings along an address map.
private theorem natCard_isLocalLabeling_image (hφ : Movable φ ρ V τ) :
    Nat.card {g // IsLocalLabeling (φ ρ) (V.image φ) (τ.image φ) g} =
      Nat.card {f // IsLocalLabeling ρ V τ f} := by
  symm
  apply Nat.card_congr
  refine
    { toFun := fun f => ⟨push φ V f.1, isLocalLabeling_push hφ f.2⟩
      invFun := fun g => ⟨pull φ V g.1, isLocalLabeling_pull hφ g.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨f, hf⟩
    apply Subtype.ext
    funext v
    by_cases hv : v ∈ V
    · exact pull_apply hφ hv (push_apply hφ f hv)
    · simp [pull, hv, hf.out v hv]
  · rintro ⟨g, hg⟩
    apply Subtype.ext
    funext p
    by_cases hp : p ∈ V.image φ
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨t, -, e⟩ := Finset.mem_image.1 (hg.mem _ hp)
      simp only
      rw [push_apply hφ _ hv, pull_apply hφ hv e.symm, e]
    · simp [push, hp, hg.out p hp]

end Transport


/-! ### Branches -/

-- `A` is a branch hanging from the address `ρ` in direction `a`, with tips `τA`.
private structure Branch (ρ : List Bool) (a : Bool) (A τA : Finset (List Bool)) : Prop where
  root : ρ ++ [a] ∈ A
  ext : ∀ v ∈ A, ρ ++ [a] <+: v
  closed : ∀ v ∈ A, v ≠ ρ ++ [a] → v.dropLast ∈ A
  sub : τA ⊆ A

namespace Branch

variable {ρ : List Bool} {a b : Bool} {A τA B τB : Finset (List Bool)}

private theorem length_lt (hA : Branch ρ a A τA) {v : List Bool} (hv : v ∈ A) :
    ρ.length < v.length := by
  have := (hA.ext v hv).length_le
  simp only [List.length_append, List.length_singleton] at this
  omega

private theorem ne_root (hA : Branch ρ a A τA) {v : List Bool} (hv : v ∈ A) : v ≠ ρ := by
  rintro rfl
  exact absurd (hA.length_lt hv) (lt_irrefl _)

private theorem not_prefix_root (hA : Branch ρ a A τA) {v : List Bool} (hv : v ∈ A) :
    ¬ v <+: ρ := fun h => by
  have := h.length_le
  have := hA.length_lt hv
  omega

private theorem incomp (hA : Branch ρ a A τA) (hB : Branch ρ b B τB) (hab : a ≠ b)
    {x y : List Bool} (hx : x ∈ A) (hy : y ∈ B) : ¬ x <+: y := by
  intro h
  have h1 : ρ ++ [a] <+: y := (hA.ext x hx).trans h
  have h2 := hB.ext y hy
  have : ρ ++ [a] = ρ ++ [b] :=
    (List.prefix_of_prefix_length_le h1 h2 (by simp)).eq_of_length (by simp)
  exact hab (by simpa using this)

-- Labels on a branch descend into it or come from its parent.
private theorem label_cases (hB : Branch ρ b B τB) {f : List Bool → List Bool}
    (hup : ∀ v ∈ B, v <+: f v ∨ f v = f v.dropLast) (hdesc : ∀ v ∈ B, v <+: f v → f v ∈ τB) :
    ∀ v ∈ B, f v ∈ τB ∨ f v = f ρ := by
  suffices ∀ n, ∀ v ∈ B, v.length = n → f v ∈ τB ∨ f v = f ρ from fun v hv => this _ v hv rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv hn
    rcases hup v hv with h | h
    · exact Or.inl (hdesc v hv h)
    · by_cases hr : v = ρ ++ [b]
      · subst hr
        rw [h, List.dropLast_concat]
        exact Or.inr rfl
      · rw [h]
        refine ih _ ?_ _ (hB.closed v hv hr) rfl
        rw [← hn, List.length_dropLast]
        have := hB.length_lt hv
        omega

end Branch

open Classical in
-- The labeling of a branch with its parent as an extra tip: labels equal to `c` become `σ`.
private noncomputable def starPart (σ : List Bool) (B : Finset (List Bool)) (c : List Bool)
    (f : List Bool → List Bool) : List Bool → List Bool :=
  fun v => if v ∈ B then (if f v = c then σ else f v) else if v = σ then σ else v

private theorem starPart_of_mem {σ c : List Bool} {B : Finset (List Bool)}
    {f : List Bool → List Bool} {v : List Bool} (hv : v ∈ B) :
    starPart σ B c f v = if f v = c then σ else f v := by
  simp [starPart, hv]

private theorem starPart_root {σ c : List Bool} {B : Finset (List Bool)}
    {f : List Bool → List Bool} (hσ : σ ∉ B) : starPart σ B c f σ = σ := by
  simp [starPart, hσ]

-- The star part is a labeling.
private theorem isLocalLabeling_starPart {σ c : List Bool} {b : Bool}
    {B τB : Finset (List Bool)} (hB : Branch σ b B τB) {f : List Bool → List Bool}
    (hfσ : f σ = c) (hc : c ∉ τB) (hcases : ∀ v ∈ B, f v ∈ τB ∨ f v = c)
    (htip : ∀ t ∈ τB, f t = t) (hup : ∀ v ∈ B, v <+: f v ∨ f v = f v.dropLast)
    (hdown : ∀ v ∈ B, v <+: f v.dropLast → f v = f v.dropLast) (hext : ∀ v ∈ B, ¬ v <+: c) :
    IsLocalLabeling σ (insert σ B) (insert σ τB) (starPart σ B c f) := by
  have hσ : σ ∉ B := fun h => hB.ne_root h rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · rw [starPart_root hσ]; exact Finset.mem_insert_self _ _
    · rw [starPart_of_mem hv]
      split_ifs with h
      · exact Finset.mem_insert_self _ _
      · rcases hcases v hv with h' | h'
        · exact Finset.mem_insert_of_mem h'
        · exact absurd h' h
  · intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact starPart_root hσ
    · rw [starPart_of_mem (hB.sub ht), htip t ht, ite_eq_right (fun e : t = c => hc (e ▸ ht))]
  · intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · rw [starPart_root hσ]; exact Or.inl (List.prefix_refl _)
    · rcases hup v hv with h | h
      · have hne : f v ≠ c := fun e => hext v hv (e ▸ h)
        rw [starPart_of_mem hv, ite_eq_right hne]
        exact Or.inl h
      · refine Or.inr ⟨hB.ne_root hv, ?_⟩
        by_cases hr : v = σ ++ [b]
        · subst hr
          rw [List.dropLast_concat, starPart_root hσ, starPart_of_mem hv, h,
            List.dropLast_concat, hfσ, ite_eq_left rfl]
        · rw [starPart_of_mem hv, starPart_of_mem (hB.closed v hv hr), h]
  · intro v hv h0 h
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact absurd rfl h0
    · by_cases hr : v = σ ++ [b]
      · subst hr
        rw [List.dropLast_concat, starPart_root hσ] at h
        exact absurd h (Branch.not_prefix_root hB hv)
      · have hu := hB.closed v hv hr
        rw [starPart_of_mem hu] at h ⊢
        split_ifs at h with h1
        · exact absurd h (Branch.not_prefix_root hB hv)
        · rw [starPart_of_mem hv, hdown v hv h, ite_eq_right h1]
  · intro v hv
    have h1 : v ≠ σ := fun e => hv (e ▸ Finset.mem_insert_self _ _)
    have h2 : v ∉ B := fun e => hv (Finset.mem_insert_of_mem e)
    simp [starPart, h1, h2]

-- Labels glued in from a star part.
private theorem unstar_props {σ c : List Bool} {b : Bool} {B τB : Finset (List Bool)}
    (hB : Branch σ b B τB) {h : List Bool → List Bool}
    (hh : IsLocalLabeling σ (insert σ B) (insert σ τB) h) {F : List Bool → List Bool}
    (hFB : ∀ v ∈ B, F v = if h v = σ then c else h v) (hFσ : F σ = c)
    (hext : ∀ v ∈ B, ¬ v <+: c) :
    (∀ v ∈ B, F v ∈ τB ∨ F v = c) ∧ (∀ t ∈ τB, F t = t) ∧
      (∀ v ∈ B, v <+: F v ∨ F v = F v.dropLast) ∧
      (∀ v ∈ B, v <+: F v.dropLast → F v = F v.dropLast) := by
  have hσ : σ ∉ B := fun e => hB.ne_root e rfl
  have hhσ : h σ = σ := hh.tip σ (Finset.mem_insert_self _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [hFB v hv]
    split_ifs with h1
    · exact Or.inr rfl
    · rcases Finset.mem_insert.1 (hh.mem v (Finset.mem_insert_of_mem hv)) with h2 | h2
      · exact absurd h2 h1
      · exact Or.inl h2
  · intro t ht
    rw [hFB t (hB.sub ht), hh.tip t (Finset.mem_insert_of_mem ht),
      ite_eq_right (fun e : t = σ => hσ (e ▸ hB.sub ht))]
  · intro v hv
    rcases hh.up v (Finset.mem_insert_of_mem hv) with h1 | ⟨-, h1⟩
    · have hne : h v ≠ σ := fun e => Branch.not_prefix_root hB hv (e ▸ h1)
      rw [hFB v hv, ite_eq_right hne]
      exact Or.inl h1
    · right
      by_cases hr : v = σ ++ [b]
      · subst hr
        rw [List.dropLast_concat, hFσ, hFB _ hv, h1, List.dropLast_concat, hhσ, ite_eq_left rfl]
      · rw [hFB v hv, hFB _ (hB.closed v hv hr), h1]
  · intro v hv h1
    by_cases hr : v = σ ++ [b]
    · subst hr
      rw [List.dropLast_concat, hFσ] at h1
      exact absurd h1 (hext _ hv)
    · have hu := hB.closed v hv hr
      rw [hFB _ hu] at h1 ⊢
      split_ifs at h1 with h2
      · exact absurd h1 (hext _ hv)
      · rw [hFB v hv, hh.down v (Finset.mem_insert_of_mem hv) (hB.ne_root hv) h1, ite_eq_right h2]


/-! ### Splitting at a binary node -/

section Split

variable {ρ : List Bool} {a b : Bool} {A τA B τB : Finset (List Bool)}

private theorem Branch.disjoint (hA : Branch ρ a A τA) (hB : Branch ρ b B τB) (hab : a ≠ b)
    {x : List Bool} (hx : x ∈ A) (hy : x ∈ B) : False :=
  hA.incomp hB hab hx hy (List.prefix_refl x)

open Classical in
private noncomputable def restrictTo (A : Finset (List Bool)) (f : List Bool → List Bool) :
    List Bool → List Bool := fun v => if v ∈ A then f v else v

open Classical in
-- Glue a labeling of `A` and a star labeling of `B` at `ρ`, whose label comes from `A`.
private noncomputable def glueFork (ρ : List Bool) (a : Bool) (A B : Finset (List Bool))
    (g h : List Bool → List Bool) : List Bool → List Bool :=
  fun v => if v ∈ A then g v else if v ∈ B then (if h v = ρ then g (ρ ++ [a]) else h v)
    else if v = ρ then g (ρ ++ [a]) else v

private theorem mem_fork_left {v : List Bool} (hv : v ∈ A) : v ∈ insert ρ (A ∪ B) :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _ hv)

private theorem mem_fork_right {v : List Bool} (hv : v ∈ B) : v ∈ insert ρ (A ∪ B) :=
  Finset.mem_insert_of_mem (Finset.mem_union_right _ hv)

/-- For branches `A` and `B` hanging from `ρ` in different directions, a tip of `τA ∪ τB` lying
below a node of `A` is a tip of `τA`. -/
private theorem Branch.desc_mem (hA : Branch ρ a A τA) (hB : Branch ρ b B τB) (hab : a ≠ b)
    {x y : List Bool} (hx : x ∈ A) (hy : y ∈ τA ∪ τB) (h : x <+: y) : y ∈ τA := by
  rcases Finset.mem_union.1 hy with h' | h'
  · exact h'
  · exact absurd h (hA.incomp hB hab hx (hB.sub h'))

-- Splitting at a binary node whose label comes from one side.
private noncomputable def forkEquiv (hA : Branch ρ a A τA) (hB : Branch ρ b B τB) (hab : a ≠ b) :
    {f // IsLocalLabeling ρ (insert ρ (A ∪ B)) (τA ∪ τB) f ∧ f ρ ∈ τA} ≃
      {g // IsLocalLabeling (ρ ++ [a]) A τA g} ×
        {h // IsLocalLabeling ρ (insert ρ B) (insert ρ τB) h} := by
  have hρA : ρ ∉ A := fun e => hA.ne_root e rfl
  have hρB : ρ ∉ B := fun e => hB.ne_root e rfl
  -- facts about labelings of the fork
  have K : ∀ f, IsLocalLabeling ρ (insert ρ (A ∪ B)) (τA ∪ τB) f → f ρ ∈ τA →
      (∀ v ∈ A, f v ∈ τA) ∧ (∀ v ∈ B, f v ∈ τB ∨ f v = f ρ) ∧ f (ρ ++ [a]) = f ρ := by
    intro f hf hρ
    have upA : ∀ v ∈ A, v <+: f v ∨ f v = f v.dropLast := fun v hv =>
      (hf.up v (mem_fork_left hv)).imp_right And.right
    have upB : ∀ v ∈ B, v <+: f v ∨ f v = f v.dropLast := fun v hv =>
      (hf.up v (mem_fork_right hv)).imp_right And.right
    have descA : ∀ w ∈ A, w <+: f w → f w ∈ τA := fun w hw h =>
      hA.desc_mem hB hab hw (hf.mem w (mem_fork_left hw)) h
    refine ⟨fun v hv => ?_, Branch.label_cases hB upB ?_, ?_⟩
    · rcases Branch.label_cases hA upA descA v hv with h | h
      · exact h
      · exact h ▸ hρ
    · intro w hw h
      exact hB.desc_mem hA (Ne.symm hab) hw
        (Finset.union_comm τA τB ▸ hf.mem w (mem_fork_right hw)) h
    · have := hf.down _ (mem_fork_left hA.root) (hA.ne_root hA.root)
        (by rw [List.dropLast_concat]; exact hA.ext _ (hA.sub hρ))
      rwa [List.dropLast_concat] at this
  refine
    { toFun := fun f => (⟨restrictTo A f.1, ?_⟩, ⟨starPart ρ B (f.1 ρ) f.1, ?_⟩)
      invFun := fun gh => ⟨glueFork ρ a A B gh.1.1 gh.2.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · -- the left part
    obtain ⟨f, hf, hρ⟩ := f
    obtain ⟨K1, -, -⟩ := K f hf hρ
    have hr : ∀ v ∈ A, restrictTo A f v = f v := fun v hv => by simp [restrictTo, hv]
    refine ⟨fun v hv => (hr v hv).symm ▸ K1 v hv, fun t ht => ?_, fun v hv => ?_,
      fun v hv h0 h => ?_, fun v hv => by simp [restrictTo, hv]⟩
    · rw [hr t (hA.sub ht), hf.tip t (Finset.mem_union_left _ ht)]
    · rw [hr v hv]
      rcases hf.up v (mem_fork_left hv) with h | ⟨-, h⟩
      · exact Or.inl h
      · by_cases h0 : v = ρ ++ [a]
        · exact Or.inl (h0 ▸ hA.ext _ (hA.sub (K1 _ hA.root)))
        · exact Or.inr ⟨h0, by rw [hr _ (hA.closed v hv h0)]; exact h⟩
    · have hu := hA.closed v hv h0
      rw [hr _ hu] at h ⊢
      rw [hr v hv]
      exact hf.down v (mem_fork_left hv) (hA.ne_root hv) h
  · -- the star part
    obtain ⟨f, hf, hρ⟩ := f
    obtain ⟨-, K2, -⟩ := K f hf hρ
    exact isLocalLabeling_starPart hB rfl
      (fun h => Branch.disjoint hA hB hab (hA.sub hρ) (hB.sub h)) K2
      (fun t ht => hf.tip t (Finset.mem_union_right _ ht))
      (fun v hv => (hf.up v (mem_fork_right hv)).imp_right And.right)
      (fun v hv h => hf.down v (mem_fork_right hv) (hB.ne_root hv) h)
      (fun v hv => hB.incomp hA (Ne.symm hab) hv (hA.sub hρ))
  · -- gluing
    obtain ⟨⟨g, hg⟩, ⟨h, hh⟩⟩ := gh
    simp only
    set F := glueFork ρ a A B g h with hF
    have hgr : g (ρ ++ [a]) ∈ τA := hg.mem _ hA.root
    have hFA : ∀ v ∈ A, F v = g v := fun v hv => by simp [hF, glueFork, hv]
    have hFB : ∀ v ∈ B, F v = if h v = ρ then g (ρ ++ [a]) else h v := fun v hv => by
      have : v ∉ A := fun e => Branch.disjoint hA hB hab e hv
      simp [hF, glueFork, hv, this]
    have hFρ : F ρ = g (ρ ++ [a]) := by simp [hF, glueFork, hρA, hρB]
    obtain ⟨U1, U2, U3, U4⟩ := unstar_props hB hh hFB hFρ
      (fun v hv => hB.incomp hA (Ne.symm hab) hv (hA.sub hgr))
    refine ⟨⟨fun v hv => ?_, fun t ht => ?_, fun v hv => ?_, fun v hv h0 h1 => ?_,
      fun v hv => ?_⟩, by rw [hFρ]; exact hgr⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [hFρ]; exact Finset.mem_union_left _ hgr
      rcases Finset.mem_union.1 hv with hv | hv
      · rw [hFA v hv]; exact Finset.mem_union_left _ (hg.mem v hv)
      · rcases U1 v hv with h1 | h1
        · exact Finset.mem_union_right _ h1
        · rw [h1]; exact Finset.mem_union_left _ hgr
    · rcases Finset.mem_union.1 ht with ht | ht
      · rw [hFA t (hA.sub ht), hg.tip t ht]
      · exact U2 t ht
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [hFρ]
        exact Or.inl ((List.prefix_append _ _).trans (hA.ext _ (hA.sub hgr)))
      rcases Finset.mem_union.1 hv with hv | hv
      · rcases hg.up v hv with h1 | ⟨h0, h1⟩
        · exact Or.inl (by rw [hFA v hv]; exact h1)
        · exact Or.inr ⟨hA.ne_root hv, by rw [hFA v hv, hFA _ (hA.closed v hv h0), h1]⟩
      · exact (U3 v hv).imp_right fun h1 => ⟨hB.ne_root hv, h1⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact absurd rfl h0
      rcases Finset.mem_union.1 hv with hv | hv
      · by_cases hr : v = ρ ++ [a]
        · subst hr
          rw [List.dropLast_concat, hFρ, hFA _ hv]
        · have hu := hA.closed v hv hr
          rw [hFA _ hu] at h1 ⊢
          rw [hFA v hv]
          exact hg.down v hv hr h1
      · exact U4 v hv h1
    · have h1 : v ≠ ρ := fun e => hv (e ▸ Finset.mem_insert_self _ _)
      have h2 : v ∉ A := fun e => hv (mem_fork_left e)
      have h3 : v ∉ B := fun e => hv (mem_fork_right e)
      simp [hF, glueFork, h1, h2, h3]
  · -- left inverse
    rintro ⟨f, hf, hρ⟩
    obtain ⟨K1, K2, K3⟩ := K f hf hρ
    apply Subtype.ext
    funext v
    simp only [glueFork, restrictTo, starPart, hA.root, ite_true]
    by_cases hvA : v ∈ A
    · simp [hvA]
    by_cases hvB : v ∈ B
    · simp only [hvA, hvB, ite_false, ite_true]
      by_cases hc : f v = f ρ
      · simp [hc, K3]
      · have hne : f v ≠ ρ := fun e => by
          have := hf.mem v (mem_fork_right hvB)
          rw [e] at this
          rcases Finset.mem_union.1 this with h' | h'
          · exact hρA (hA.sub h')
          · exact hρB (hB.sub h')
        simp [hc, hne]
    by_cases hv : v = ρ
    · subst hv; simp [hvA, hvB, K3]
    · have : v ∉ insert ρ (A ∪ B) := by simp [hv, hvA, hvB]
      simp [hvA, hvB, hv, hf.out v this]
  · -- right inverse
    rintro ⟨⟨g, hg⟩, ⟨h, hh⟩⟩
    have hgr : g (ρ ++ [a]) ∈ τA := hg.mem _ hA.root
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · funext v
      by_cases hvA : v ∈ A
      · simp [restrictTo, glueFork, hvA]
      · simp [restrictTo, hvA, hg.out v hvA]
    · funext v
      have hFρ : glueFork ρ a A B g h ρ = g (ρ ++ [a]) := by simp [glueFork, hρA, hρB]
      simp only
      rw [hFρ]
      by_cases hvB : v ∈ B
      · have hvA : v ∉ A := fun e => Branch.disjoint hA hB hab e hvB
        rw [starPart_of_mem hvB]
        simp only [glueFork, hvA, hvB, ite_false, ite_true]
        by_cases hc : h v = ρ
        · simp [hc]
        · have hhv : h v ∈ τB := by
            rcases Finset.mem_insert.1 (hh.mem v (Finset.mem_insert_of_mem hvB)) with h' | h'
            · exact absurd h' hc
            · exact h'
          have : h v ≠ g (ρ ++ [a]) := fun e =>
            Branch.disjoint hA hB hab (hA.sub hgr) (hB.sub (e ▸ hhv))
          simp [hc, this]
      · by_cases hv : v = ρ
        · subst hv
          rw [starPart_root hρB, hh.tip _ (Finset.mem_insert_self _ _)]
        · have : v ∉ insert ρ B := by simp [hv, hvB]
          simp [starPart, hvB, hv, hh.out v this]

end Split


/-! ### Splitting a planted tree -/

section Planted

variable {ρ : List Bool} {c a b : Bool} {A τA B τB : Finset (List Bool)}

private theorem not_prefix_short {ρ v : List Bool} {c : Bool} {a : Bool}
    {A τA : Finset (List Bool)} (hA : Branch (ρ ++ [c]) a A τA) (hv : v ∈ A) : ¬ v <+: ρ :=
  fun h => hA.not_prefix_root hv (h.trans (List.prefix_append _ _))

private theorem short_notMem {ρ : List Bool} {c : Bool} {a : Bool}
    {A τA : Finset (List Bool)} (hA : Branch (ρ ++ [c]) a A τA) : ρ ∉ A :=
  fun h => not_prefix_short hA h (List.prefix_refl ρ)

private theorem ne_append_singleton {ρ : List Bool} {c : Bool} : ρ ≠ ρ ++ [c] := by
  intro h
  have := congrArg List.length h
  simp at this

-- Labels in the planted tree with root `ρ ++ [c]`.
private theorem planted_cases (hA : Branch (ρ ++ [c]) a A τA) (hB : Branch (ρ ++ [c]) b B τB)
    (hab : a ≠ b) {f : List Bool → List Bool}
    (hf : IsLocalLabeling ρ (insert ρ (insert (ρ ++ [c]) (A ∪ B))) (insert ρ (τA ∪ τB)) f) :
    (∀ v ∈ A, f v ∈ τA ∨ f v = f (ρ ++ [c])) ∧ (∀ v ∈ B, f v ∈ τB ∨ f v = f (ρ ++ [c])) := by
  have memA : ∀ {v}, v ∈ A → v ∈ insert ρ (insert (ρ ++ [c]) (A ∪ B)) := fun hv =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hv))
  have memB : ∀ {v}, v ∈ B → v ∈ insert ρ (insert (ρ ++ [c]) (A ∪ B)) := fun hv =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hv))
  refine ⟨Branch.label_cases hA (fun v hv => (hf.up v (memA hv)).imp_right And.right) ?_,
    Branch.label_cases hB (fun v hv => (hf.up v (memB hv)).imp_right And.right) ?_⟩
  · intro w hw h
    rcases Finset.mem_insert.1 (hf.mem w (memA hw)) with h' | h'
    · exact absurd (h' ▸ h) (not_prefix_short hA hw)
    exact hA.desc_mem hB hab hw h' h
  · intro w hw h
    rcases Finset.mem_insert.1 (hf.mem w (memB hw)) with h' | h'
    · exact absurd (h' ▸ h) (not_prefix_short hB hw)
    exact hB.desc_mem hA (Ne.symm hab) hw (Finset.union_comm τA τB ▸ h') h

-- A planted tree whose root keeps its own label.
private theorem planted_iff (hA : Branch (ρ ++ [c]) a A τA) (hB : Branch (ρ ++ [c]) b B τB)
    (hab : a ≠ b) {f : List Bool → List Bool} :
    (IsLocalLabeling ρ (insert ρ (insert (ρ ++ [c]) (A ∪ B))) (insert ρ (τA ∪ τB)) f ∧
        f (ρ ++ [c]) ≠ ρ) ↔
      IsLocalLabeling (ρ ++ [c]) (insert (ρ ++ [c]) (A ∪ B)) (τA ∪ τB) f := by
  have hρA := short_notMem hA
  have hρB := short_notMem hB
  have hρ' : ρ ∉ insert (ρ ++ [c]) (A ∪ B) := by
    simp [hρA, hρB]
  have hne' : ∀ v ∈ insert (ρ ++ [c]) (A ∪ B), v ≠ ρ := fun v hv e => hρ' (e ▸ hv)
  constructor
  · rintro ⟨hf, hne⟩
    have hfρ : f ρ = ρ := hf.tip ρ (Finset.mem_insert_self _ _)
    have hV : ∀ {v}, v ∈ insert (ρ ++ [c]) (A ∪ B) →
        v ∈ insert ρ (insert (ρ ++ [c]) (A ∪ B)) := fun hv => Finset.mem_insert_of_mem hv
    have hroot : f (ρ ++ [c]) ∈ τA ∪ τB := by
      rcases Finset.mem_insert.1 (hf.mem _ (hV (Finset.mem_insert_self _ _))) with h | h
      · exact absurd h hne
      · exact h
    obtain ⟨cA, cB⟩ := planted_cases hA hB hab hf
    refine ⟨fun v hv => ?_, fun t ht => hf.tip t (Finset.mem_insert_of_mem ht),
      fun v hv => ?_, fun v hv h0 h => hf.down v (hV hv) (hne' v hv) h, fun v hv => ?_⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hroot
      rcases Finset.mem_union.1 hv with hv | hv
      · rcases cA v hv with h | h
        · exact Finset.mem_union_left _ h
        · exact h ▸ hroot
      · rcases cB v hv with h | h
        · exact Finset.mem_union_right _ h
        · exact h ▸ hroot
    · rcases hf.up v (hV hv) with h | ⟨-, h⟩
      · exact Or.inl h
      · refine Or.inr ⟨?_, h⟩
        rintro rfl
        rw [List.dropLast_concat, hfρ] at h
        exact hne h
    · by_cases h : v = ρ
      · rw [h, hfρ]
      · exact hf.out v (by simp [h, hv])
  · intro hg
    have hgρ : f ρ = ρ := hg.out ρ hρ'
    refine ⟨⟨fun v hv => ?_, fun t ht => ?_, fun v hv => ?_, fun v hv h0 h => ?_,
      fun v hv => hg.out v (fun e => hv (Finset.mem_insert_of_mem e))⟩, ?_⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [hgρ]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hg.mem v hv)
    · rcases Finset.mem_insert.1 ht with rfl | ht
      · exact hgρ
      · exact hg.tip t ht
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [hgρ]; exact Or.inl (List.prefix_refl _)
      · exact (hg.up v hv).imp_right fun h => ⟨hne' v hv, h.2⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact absurd rfl h0
      by_cases hr : v = ρ ++ [c]
      · subst hr
        rw [List.dropLast_concat, hgρ] at h
        exact absurd h.length_le (by simp)
      · exact hg.down v hv hr h
    · intro e
      have := hg.mem _ (Finset.mem_insert_self _ _)
      rw [e] at this
      rcases Finset.mem_union.1 this with h | h
      · exact hρA (hA.sub h)
      · exact hρB (hB.sub h)

open Classical in
-- Glue two star labelings at the root of a planted tree that joins the extra tip's part.
private noncomputable def gluePlanted (ρ ρ' : List Bool) (A B : Finset (List Bool))
    (g h : List Bool → List Bool) : List Bool → List Bool :=
  fun v => if v ∈ A then (if g v = ρ' then ρ else g v)
    else if v ∈ B then (if h v = ρ' then ρ else h v) else if v = ρ' then ρ else v

-- A planted tree whose root joins the extra tip's part.
private noncomputable def plantedEquiv (hA : Branch (ρ ++ [c]) a A τA)
    (hB : Branch (ρ ++ [c]) b B τB) (hab : a ≠ b) :
    {f // IsLocalLabeling ρ (insert ρ (insert (ρ ++ [c]) (A ∪ B))) (insert ρ (τA ∪ τB)) f ∧
        f (ρ ++ [c]) = ρ} ≃
      {g // IsLocalLabeling (ρ ++ [c]) (insert (ρ ++ [c]) A) (insert (ρ ++ [c]) τA) g} ×
        {h // IsLocalLabeling (ρ ++ [c]) (insert (ρ ++ [c]) B) (insert (ρ ++ [c]) τB) h} := by
  have hρA := short_notMem hA
  have hρB := short_notMem hB
  have hρ'A : ρ ++ [c] ∉ A := fun e => hA.ne_root e rfl
  have hρ'B : ρ ++ [c] ∉ B := fun e => hB.ne_root e rfl
  have hρρ' : ρ ≠ ρ ++ [c] := ne_append_singleton
  have memA : ∀ {v}, v ∈ A → v ∈ insert ρ (insert (ρ ++ [c]) (A ∪ B)) := fun hv =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hv))
  have memB : ∀ {v}, v ∈ B → v ∈ insert ρ (insert (ρ ++ [c]) (A ∪ B)) := fun hv =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hv))
  have hshortA : ∀ v ∈ A, ¬ v <+: ρ := fun v hv => not_prefix_short hA hv
  have hshortB : ∀ v ∈ B, ¬ v <+: ρ := fun v hv => not_prefix_short hB hv
  have hρτA : ρ ∉ τA := fun e => hρA (hA.sub e)
  have hρτB : ρ ∉ τB := fun e => hρB (hB.sub e)
  refine
    { toFun := fun f => (⟨starPart (ρ ++ [c]) A ρ f.1, ?_⟩, ⟨starPart (ρ ++ [c]) B ρ f.1, ?_⟩)
      invFun := fun gh => ⟨gluePlanted ρ (ρ ++ [c]) A B gh.1.1 gh.2.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨f, hf, hfr⟩ := f
    obtain ⟨cA, -⟩ := planted_cases hA hB hab hf
    exact isLocalLabeling_starPart hA hfr hρτA
      (fun v hv => (cA v hv).imp_right fun h => h.trans hfr)
      (fun t ht => hf.tip t (Finset.mem_insert_of_mem (Finset.mem_union_left _ ht)))
      (fun v hv => (hf.up v (memA hv)).imp_right And.right)
      (fun v hv h => hf.down v (memA hv) (fun e => hρA (e ▸ hv)) h) hshortA
  · obtain ⟨f, hf, hfr⟩ := f
    obtain ⟨-, cB⟩ := planted_cases hA hB hab hf
    exact isLocalLabeling_starPart hB hfr hρτB
      (fun v hv => (cB v hv).imp_right fun h => h.trans hfr)
      (fun t ht => hf.tip t (Finset.mem_insert_of_mem (Finset.mem_union_right _ ht)))
      (fun v hv => (hf.up v (memB hv)).imp_right And.right)
      (fun v hv h => hf.down v (memB hv) (fun e => hρB (e ▸ hv)) h) hshortB
  · obtain ⟨⟨g, hg⟩, ⟨h, hh⟩⟩ := gh
    simp only
    set F := gluePlanted ρ (ρ ++ [c]) A B g h with hF
    have hFA : ∀ v ∈ A, F v = if g v = ρ ++ [c] then ρ else g v := fun v hv => by
      simp [hF, gluePlanted, hv]
    have hFB : ∀ v ∈ B, F v = if h v = ρ ++ [c] then ρ else h v := fun v hv => by
      have : v ∉ A := fun e => Branch.disjoint hA hB hab e hv
      simp [hF, gluePlanted, hv, this]
    have hFr : F (ρ ++ [c]) = ρ := by simp [hF, gluePlanted, hρ'A, hρ'B]
    have hFρ : F ρ = ρ := by simp [hF, gluePlanted, hρA, hρB, hρρ']
    obtain ⟨A1, A2, A3, A4⟩ := unstar_props hA hg hFA hFr hshortA
    obtain ⟨B1, B2, B3, B4⟩ := unstar_props hB hh hFB hFr hshortB
    refine ⟨⟨fun v hv => ?_, fun t ht => ?_, fun v hv => ?_, fun v hv h0 h1 => ?_,
      fun v hv => ?_⟩, hFr⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [hFρ]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [hFr]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_union.1 hv with hv | hv
      · rcases A1 v hv with h1 | h1
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h1)
        · rw [h1]; exact Finset.mem_insert_self _ _
      · rcases B1 v hv with h1 | h1
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h1)
        · rw [h1]; exact Finset.mem_insert_self _ _
    · rcases Finset.mem_insert.1 ht with rfl | ht
      · exact hFρ
      rcases Finset.mem_union.1 ht with ht | ht
      · exact A2 t ht
      · exact B2 t ht
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [hFρ]; exact Or.inl (List.prefix_refl _)
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact Or.inr ⟨hρρ'.symm, by rw [hFr, List.dropLast_concat, hFρ]⟩
      rcases Finset.mem_union.1 hv with hv | hv
      · exact (A3 v hv).imp_right fun h1 => ⟨fun e => hρA (e ▸ hv), h1⟩
      · exact (B3 v hv).imp_right fun h1 => ⟨fun e => hρB (e ▸ hv), h1⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact absurd rfl h0
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [hFr, List.dropLast_concat, hFρ]
      rcases Finset.mem_union.1 hv with hv | hv
      · exact A4 v hv h1
      · exact B4 v hv h1
    · have h1 : v ≠ ρ := fun e => hv (e ▸ Finset.mem_insert_self _ _)
      have h2 : v ≠ ρ ++ [c] := fun e => hv (e ▸ Finset.mem_insert_of_mem
        (Finset.mem_insert_self _ _))
      have h3 : v ∉ A := fun e => hv (memA e)
      have h4 : v ∉ B := fun e => hv (memB e)
      simp [hF, gluePlanted, h2, h3, h4]
  · rintro ⟨f, hf, hfr⟩
    have hfρ : f ρ = ρ := hf.tip ρ (Finset.mem_insert_self _ _)
    have hne : ∀ v, v ∈ A ∨ v ∈ B → f v ≠ ρ → f v ≠ ρ ++ [c] := fun v hv h1 e => by
      have := hf.mem v (hv.elim memA memB)
      rw [e] at this
      rcases Finset.mem_insert.1 this with h' | h'
      · exact hρρ' h'.symm
      rcases Finset.mem_union.1 h' with h' | h'
      · exact hρ'A (hA.sub h')
      · exact hρ'B (hB.sub h')
    apply Subtype.ext
    funext v
    by_cases hvA : v ∈ A
    · simp only [gluePlanted, hvA, ite_true, starPart_of_mem hvA]
      by_cases h1 : f v = ρ
      · simp [h1]
      · simp [h1, hne v (Or.inl hvA) h1]
    by_cases hvB : v ∈ B
    · simp only [gluePlanted, hvA, hvB, ite_true, ite_false, starPart_of_mem hvB]
      by_cases h1 : f v = ρ
      · simp [h1]
      · simp [h1, hne v (Or.inr hvB) h1]
    by_cases hv1 : v = ρ ++ [c]
    · subst hv1; simp [gluePlanted, hvA, hvB, hfr]
    by_cases hv2 : v = ρ
    · subst hv2; simp [gluePlanted, hvA, hvB, hρρ', hfρ]
    · have : v ∉ insert ρ (insert (ρ ++ [c]) (A ∪ B)) := by simp [hv1, hv2, hvA, hvB]
      simp [gluePlanted, hvA, hvB, hv1, hf.out v this]
  · rintro ⟨⟨g, hg⟩, ⟨h, hh⟩⟩
    have key : ∀ {X τX : Finset (List Bool)} {k : List Bool → List Bool},
        IsLocalLabeling (ρ ++ [c]) (insert (ρ ++ [c]) X) (insert (ρ ++ [c]) τX) k →
        ρ ∉ X → ρ ++ [c] ∉ X → τX ⊆ X → ∀ F : List Bool → List Bool,
        (∀ v ∈ X, F v = if k v = ρ ++ [c] then ρ else k v) → F (ρ ++ [c]) = ρ →
        starPart (ρ ++ [c]) X ρ F = k := by
      intro X τX k hk hρX hρ'X hτX F hFX hFr
      funext v
      by_cases hv : v ∈ X
      · rw [starPart_of_mem hv, hFX v hv]
        by_cases h1 : k v = ρ ++ [c]
        · simp [h1]
        · have : k v ≠ ρ := fun e => by
            have := hk.mem v (Finset.mem_insert_of_mem hv)
            rw [e] at this
            rcases Finset.mem_insert.1 this with h' | h'
            · exact hρρ' h'
            · exact hρX (hτX h')
          simp [h1, this]
      · by_cases h1 : v = ρ ++ [c]
        · subst h1; rw [starPart_root hρ'X, hk.tip _ (Finset.mem_insert_self _ _)]
        · have : v ∉ insert (ρ ++ [c]) X := by simp [h1, hv]
          simp [starPart, hv, h1, hk.out v this]
    have hFr : gluePlanted ρ (ρ ++ [c]) A B g h (ρ ++ [c]) = ρ := by
      simp [gluePlanted, hρ'A, hρ'B]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact key hg hρA hρ'A hA.sub _ (fun v hv => by simp [gluePlanted, hv]) hFr
    · refine key hh hρB hρ'B hB.sub _ (fun v hv => ?_) hFr
      have : v ∉ A := fun e => Branch.disjoint hA hB hab e hv
      simp [gluePlanted, hv, this]

end Planted


/-! ### Counting labelings -/

private theorem finite_isLocalLabeling (ρ : List Bool) (V τ : Finset (List Bool)) :
    Finite {f // IsLocalLabeling ρ V τ f} := by
  refine Finite.of_injective (β := V → τ) (fun f v => ⟨f.1 v, f.2.mem v v.2⟩) ?_
  intro f g h
  apply Subtype.ext
  funext v
  by_cases hv : v ∈ V
  · have := congrArg Subtype.val (congrFun h ⟨v, hv⟩)
    simpa using this
  · rw [f.2.out v hv, g.2.out v hv]

private theorem natCard_split (ρ : List Bool) (V τ : Finset (List Bool))
    (q : (List Bool → List Bool) → Prop) :
    Nat.card {f // IsLocalLabeling ρ V τ f} =
      Nat.card {f // IsLocalLabeling ρ V τ f ∧ q f} +
        Nat.card {f // IsLocalLabeling ρ V τ f ∧ ¬ q f} := by
  classical
  have := finite_isLocalLabeling ρ V τ
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun f => IsLocalLabeling ρ V τ f) q),
    ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun f => IsLocalLabeling ρ V τ f) (fun f => ¬ q f)),
    ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl _).symm

private theorem natCard_eq_one_of_eq (ρ : List Bool) (V : Finset (List Bool)) :
    Nat.card {f // IsLocalLabeling ρ V V f} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨id, fun v hv => hv, fun t _ => rfl, fun v _ => Or.inl (List.prefix_refl v),
    fun v _ _ h => ?_, fun v _ => rfl⟩, ?_⟩
  · by_cases hv : v = []
    · subst hv; rfl
    · exact absurd h (not_prefix_dropLast hv)
  · rintro ⟨f, hf⟩
    apply Subtype.ext
    funext v
    by_cases hv : v ∈ V
    · exact hf.tip v hv
    · exact hf.out v hv

/-! ### Rooted binary trees -/

-- The swap of the first step of an address, exchanging the two subtrees of the root.
private def swapHead : List Bool → List Bool
  | [] => []
  | x :: w => (!x) :: w

private theorem swapHead_swapHead (v : List Bool) : swapHead (swapHead v) = v := by
  cases v <;> simp [swapHead]

private theorem swapHead_injective : Function.Injective swapHead :=
  Function.LeftInverse.injective swapHead_swapHead

private theorem swapHead_prefix {u v : List Bool} : swapHead u <+: swapHead v ↔ u <+: v := by
  cases u with
  | nil => simp [swapHead]
  | cons x u =>
    cases v with
    | nil => simp [swapHead]
    | cons y v => simp [swapHead, List.cons_prefix_cons]

private theorem swapHead_dropLast {v : List Bool} :
    swapHead v.dropLast = (swapHead v).dropLast := by
  match v with
  | [] => rfl
  | [x] => rfl
  | x :: y :: w => simp [swapHead, List.dropLast_cons_of_ne_nil]

private theorem nil_mem_nodeAddrs (T : BinaryTree Unit) : [] ∈ nodeAddrs T := by
  cases T <;> simp [nodeAddrs]

private theorem prefixClosed_nodeAddrs : ∀ T : BinaryTree Unit, PrefixClosed (nodeAddrs T)
  | .nil => by
    intro v hv u hu
    simp only [nodeAddrs, Finset.mem_singleton] at hv ⊢
    subst hv
    exact List.prefix_nil.1 hu
  | .node _ l r => by
    intro v hv u hu
    simp only [nodeAddrs, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk] at hv ⊢
    rcases hv with rfl | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact Or.inl (List.prefix_nil.1 hu)
    · cases u with
      | nil => exact Or.inl rfl
      | cons x u =>
        obtain ⟨rfl, hu'⟩ := List.cons_prefix_cons.1 hu
        exact Or.inr (Or.inl ⟨u, prefixClosed_nodeAddrs l w hw u hu', rfl⟩)
    · cases u with
      | nil => exact Or.inl rfl
      | cons x u =>
        obtain ⟨rfl, hu'⟩ := List.cons_prefix_cons.1 hu
        exact Or.inr (Or.inr ⟨u, prefixClosed_nodeAddrs r w hw u hu', rfl⟩)

private theorem leafAddrs_subset : ∀ T : BinaryTree Unit, leafAddrs T ⊆ nodeAddrs T
  | .nil => by simp [leafAddrs, nodeAddrs]
  | .node _ l r => by
    intro v hv
    simp only [leafAddrs, nodeAddrs, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk] at hv ⊢
    rcases hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact Or.inr (Or.inl ⟨w, leafAddrs_subset l hw, rfl⟩)
    · exact Or.inr (Or.inr ⟨w, leafAddrs_subset r hw, rfl⟩)

/-- The tip labels of an admissible partition satisfy the local tree rules. Grouping
nodes with equal labels recovers the partition. -/
theorem labelOf_tree {T : BinaryTree Unit} {P : Finpartition (nodeAddrs T)}
    (hP : P ∈ admissiblePartitions (nodeAddrs T) (leafAddrs T)) :
    IsLocalLabeling [] (nodeAddrs T) (leafAddrs T) (labelOf P (leafAddrs T)) ∧
      ofLabeling (nodeAddrs T) (labelOf P (leafAddrs T)) = P := by
  refine ⟨(isLabeling_iff_isLocalLabeling (prefixClosed_nodeAddrs T) (leafAddrs_subset T)).mp
    (isLabeling_labelOf (leafAddrs_subset T) hP), ?_⟩
  exact congrArg Subtype.val ((labelingEquiv (leafAddrs_subset T)).left_inv ⟨P, hP⟩)

private theorem branch_image {V τ : Finset (List Bool)} (hV : PrefixClosed V) (h0 : [] ∈ V)
    (hτ : τ ⊆ V) (ρ : List Bool) (x : Bool) :
    Branch ρ x (V.image fun w => ρ ++ x :: w) (τ.image fun w => ρ ++ x :: w) where
  root := Finset.mem_image.2 ⟨[], h0, rfl⟩
  ext v hv := by
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hv
    exact (List.prefix_append_right_inj ρ).2 (List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩)
  closed v hv hne := by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    have hw0 : w ≠ [] := by rintro rfl; exact hne rfl
    refine Finset.mem_image.2 ⟨w.dropLast, hV w hw _ (List.dropLast_prefix w), ?_⟩
    rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_cons_of_ne_nil hw0]
  sub := Finset.image_subset_image hτ

private theorem movable_cons {V τ : Finset (List Bool)} (hV : PrefixClosed V) (hτ : τ ⊆ V)
    (x : Bool) : Movable (List.cons x) [] V τ where
  inj := List.cons_injective
  sub := hτ
  closed v hv _ := hV v hv _ (List.dropLast_prefix v)
  pre u _ v _ := by simp [List.cons_prefix_cons]
  drop v _ h0 := (List.dropLast_cons_of_ne_nil h0).symm

private theorem movable_swapHead {V τ : Finset (List Bool)} (hV : PrefixClosed V) (hτ : τ ⊆ V) :
    Movable swapHead [] V τ where
  inj := swapHead_injective
  sub := hτ
  closed v hv _ := hV v hv _ (List.dropLast_prefix v)
  pre _ _ _ _ := swapHead_prefix
  drop _ _ _ := swapHead_dropLast


/-- **The nodes of a tree with an extra tip at its root.** For a rooted binary tree `T`, this is
the node set of `T*`, the tree `T` with one extra tip attached to its root by a new edge: the extra
tip has the empty address, and each node of `T`, with address `p` in `T`, has the address
`false :: p`.

Source: M. D. Hall and C. Colijn (2019), section "New Approaches", where `T*` is obtained from `T`
by attaching a single extra tip to the root of `T` by a single edge. -/
def plantedNodes (T : BinaryTree Unit) : Finset (List Bool) :=
  insert [] ((nodeAddrs T).map ⟨List.cons false, List.cons_injective⟩)

/-- **The tips of a tree with an extra tip at its root.** For a rooted binary tree `T`, this is the
tip set of `T*`: the extra tip, with the empty address, and the tips of `T`, each with address `p`
in `T` having the address `false :: p`, as in `plantedNodes`.

Source: M. D. Hall and C. Colijn (2019), section "New Approaches", where `T*` has one more tip than
`T`. -/
def plantedTips (T : BinaryTree Unit) : Finset (List Bool) :=
  insert [] ((leafAddrs T).map ⟨List.cons false, List.cons_injective⟩)

private theorem prefixClosed_plantedNodes (T : BinaryTree Unit) :
    PrefixClosed (plantedNodes T) := by
  intro v hv u hu
  simp only [plantedNodes, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hv ⊢
  rcases hv with rfl | ⟨w, hw, rfl⟩
  · exact Or.inl (List.prefix_nil.1 hu)
  · cases u with
    | nil => exact Or.inl rfl
    | cons x u =>
      obtain ⟨rfl, hu'⟩ := List.cons_prefix_cons.1 hu
      exact Or.inr ⟨u, prefixClosed_nodeAddrs T w hw u hu', rfl⟩

private theorem plantedTips_subset (T : BinaryTree Unit) : plantedTips T ⊆ plantedNodes T :=
  Finset.insert_subset_insert _ (Finset.map_subset_map.2 (leafAddrs_subset T))

private theorem card_eq_natCard (T : BinaryTree Unit) :
    #(admissiblePartitions (nodeAddrs T) (leafAddrs T)) =
      Nat.card {f // IsLocalLabeling [] (nodeAddrs T) (leafAddrs T) f} := by
  rw [card_admissiblePartitions_eq_natCard (leafAddrs_subset T)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun f =>
    isLabeling_iff_isLocalLabeling (prefixClosed_nodeAddrs T) (leafAddrs_subset T))

private theorem card_planted_eq_natCard (T : BinaryTree Unit) :
    #(admissiblePartitions (plantedNodes T) (plantedTips T)) =
      Nat.card {f // IsLocalLabeling [] (plantedNodes T) (plantedTips T) f} := by
  rw [card_admissiblePartitions_eq_natCard (plantedTips_subset T)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun f =>
    isLabeling_iff_isLocalLabeling (prefixClosed_plantedNodes T) (plantedTips_subset T))

private theorem image_cons_eq (V : Finset (List Bool)) (x : Bool) :
    V.image (fun w => ([] : List Bool) ++ x :: w) = V.map ⟨List.cons x, List.cons_injective⟩ := by
  rw [Finset.map_eq_image]
  rfl

private theorem nodeAddrs_node (l r : BinaryTree Unit) :
    nodeAddrs (.node () l r) = insert [] ((nodeAddrs l).image (fun w => [] ++ false :: w) ∪
      (nodeAddrs r).image (fun w => [] ++ true :: w)) := by
  rw [image_cons_eq, image_cons_eq]
  rfl

private theorem leafAddrs_node (l r : BinaryTree Unit) :
    leafAddrs (.node () l r) = (leafAddrs l).image (fun w => [] ++ false :: w) ∪
      (leafAddrs r).image (fun w => [] ++ true :: w) := by
  rw [image_cons_eq, image_cons_eq]
  rfl

private theorem natCard_node (l r : BinaryTree Unit) :
    Nat.card {f // IsLocalLabeling [] (nodeAddrs (.node () l r)) (leafAddrs (.node () l r)) f} =
      Nat.card {f // IsLocalLabeling [] (nodeAddrs l) (leafAddrs l) f} *
          Nat.card {f // IsLocalLabeling [] (plantedNodes r) (plantedTips r) f} +
        Nat.card {f // IsLocalLabeling [] (nodeAddrs r) (leafAddrs r) f} *
          Nat.card {f // IsLocalLabeling [] (plantedNodes l) (plantedTips l) f} := by
  have hA := branch_image (prefixClosed_nodeAddrs l) (nil_mem_nodeAddrs l) (leafAddrs_subset l)
    [] false
  have hB := branch_image (prefixClosed_nodeAddrs r) (nil_mem_nodeAddrs r) (leafAddrs_subset r)
    [] true
  set A := (nodeAddrs l).image (fun w => [] ++ false :: w)
  set τA := (leafAddrs l).image (fun w => [] ++ false :: w)
  set B := (nodeAddrs r).image (fun w => [] ++ true :: w)
  set τB := (leafAddrs r).image (fun w => [] ++ true :: w)
  rw [nodeAddrs_node, leafAddrs_node, natCard_split [] _ _ (fun f => f [] ∈ τA)]
  -- moving the pieces back to their own trees
  have eL : Nat.card {g // IsLocalLabeling ([] ++ [false]) A τA g} =
      Nat.card {f // IsLocalLabeling [] (nodeAddrs l) (leafAddrs l) f} :=
    natCard_isLocalLabeling_image
      (movable_cons (prefixClosed_nodeAddrs l) (leafAddrs_subset l) false)
  have eR : Nat.card {g // IsLocalLabeling ([] ++ [true]) B τB g} =
      Nat.card {f // IsLocalLabeling [] (nodeAddrs r) (leafAddrs r) f} :=
    natCard_isLocalLabeling_image
      (movable_cons (prefixClosed_nodeAddrs r) (leafAddrs_subset r) true)
  have eLs : insert [] A = plantedNodes l := by
    rw [show A = _ from image_cons_eq _ _]; rfl
  have eLt : insert [] τA = plantedTips l := by
    rw [show τA = _ from image_cons_eq _ _]; rfl
  have eSwap : ∀ V : Finset (List Bool), insert [] (V.image fun w => [] ++ true :: w) =
      (insert [] (V.map ⟨List.cons false, List.cons_injective⟩)).image swapHead := by
    intro V
    ext v
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk,
      List.nil_append]
    constructor
    · rintro (rfl | ⟨w, hw, rfl⟩)
      · exact ⟨[], Or.inl rfl, rfl⟩
      · exact ⟨false :: w, Or.inr ⟨w, hw, rfl⟩, rfl⟩
    · rintro ⟨u, (rfl | ⟨w, hw, rfl⟩), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨w, hw, rfl⟩
  have eRs : insert [] B = (plantedNodes r).image swapHead := eSwap _
  have eRt : insert [] τB = (plantedTips r).image swapHead := eSwap _
  have eRstar : Nat.card {h // IsLocalLabeling [] (insert [] B) (insert [] τB) h} =
      Nat.card {f // IsLocalLabeling [] (plantedNodes r) (plantedTips r) f} := by
    rw [eRs, eRt]
    exact natCard_isLocalLabeling_image
      (movable_swapHead (prefixClosed_plantedNodes r) (plantedTips_subset r))
  have hdisj : ∀ x ∈ τA, x ∉ τB := fun x hx hx' =>
    Branch.disjoint hA hB (by decide) (hA.sub hx) (hB.sub hx')
  congr 1
  · rw [Nat.card_congr (forkEquiv hA hB (by decide)), Nat.card_prod, eL, eRstar]
  · have e : {f // IsLocalLabeling [] (insert [] (A ∪ B)) (τA ∪ τB) f ∧ ¬ f [] ∈ τA} ≃
        {f // IsLocalLabeling [] (insert [] (B ∪ A)) (τB ∪ τA) f ∧ f [] ∈ τB} := by
      refine Equiv.subtypeEquivRight fun f => ?_
      rw [Finset.union_comm B A, Finset.union_comm τB τA]
      constructor
      · rintro ⟨hf, h⟩
        refine ⟨hf, ?_⟩
        rcases Finset.mem_union.1 (hf.mem [] (Finset.mem_insert_self _ _)) with h' | h'
        · exact absurd h' h
        · exact h'
      · rintro ⟨hf, h⟩
        exact ⟨hf, fun h' => hdisj _ h' h⟩
    rw [Nat.card_congr (e.trans (forkEquiv hB hA (by decide))), Nat.card_prod, eR, eLs, eLt]


private theorem movable_consSwap {V τ : Finset (List Bool)} (hV : PrefixClosed V) (hτ : τ ⊆ V) :
    Movable (fun v => false :: swapHead v) [] V τ where
  inj := fun u v h => swapHead_injective (List.cons_injective h)
  sub := hτ
  closed v hv _ := hV v hv _ (List.dropLast_prefix v)
  pre u _ v _ := by simp [List.cons_prefix_cons, swapHead_prefix]
  drop v _ h0 := by
    have : swapHead v ≠ [] := by cases v <;> simp_all [swapHead]
    rw [List.dropLast_cons_of_ne_nil this, swapHead_dropLast]

private theorem natCard_planted_node (l r : BinaryTree Unit) :
    Nat.card {f // IsLocalLabeling [] (plantedNodes (.node () l r))
        (plantedTips (.node () l r)) f} =
      Nat.card {f // IsLocalLabeling [] (nodeAddrs (.node () l r)) (leafAddrs (.node () l r)) f} +
        Nat.card {f // IsLocalLabeling [] (plantedNodes l) (plantedTips l) f} *
          Nat.card {f // IsLocalLabeling [] (plantedNodes r) (plantedTips r) f} := by
  have hA := branch_image (prefixClosed_nodeAddrs l) (nil_mem_nodeAddrs l) (leafAddrs_subset l)
    ([] ++ [false]) false
  have hB := branch_image (prefixClosed_nodeAddrs r) (nil_mem_nodeAddrs r) (leafAddrs_subset r)
    ([] ++ [false]) true
  have eDouble : ∀ (V : Finset (List Bool)) (x : Bool),
      V.image (fun w => ([] ++ [false]) ++ x :: w) =
        (V.map ⟨List.cons x, List.cons_injective⟩).image (List.cons false) := by
    intro V x
    rw [Finset.map_eq_image, Finset.image_image]
    rfl
  have eTree : ∀ V W : Finset (List Bool),
      insert ([] ++ [false]) (V.image (fun w => ([] ++ [false]) ++ false :: w) ∪
          W.image (fun w => ([] ++ [false]) ++ true :: w)) =
        (insert [] (V.map ⟨List.cons false, List.cons_injective⟩ ∪
          W.map ⟨List.cons true, List.cons_injective⟩)).image (List.cons false) := by
    intro V W
    rw [Finset.image_insert, Finset.image_union, eDouble, eDouble]
    rfl
  have eLeaves : ∀ V W : Finset (List Bool),
      V.image (fun w => ([] ++ [false]) ++ false :: w) ∪
          W.image (fun w => ([] ++ [false]) ++ true :: w) =
        (V.map ⟨List.cons false, List.cons_injective⟩ ∪
          W.map ⟨List.cons true, List.cons_injective⟩).image (List.cons false) := by
    intro V W
    rw [Finset.image_union, eDouble, eDouble]
  have eN : plantedNodes (.node () l r) = insert [] (insert ([] ++ [false])
      ((nodeAddrs l).image (fun w => ([] ++ [false]) ++ false :: w) ∪
        (nodeAddrs r).image (fun w => ([] ++ [false]) ++ true :: w))) := by
    rw [eTree, plantedNodes, Finset.map_eq_image]
    rfl
  have eT : plantedTips (.node () l r) = insert []
      ((leafAddrs l).image (fun w => ([] ++ [false]) ++ false :: w) ∪
        (leafAddrs r).image (fun w => ([] ++ [false]) ++ true :: w)) := by
    rw [eLeaves, plantedTips, Finset.map_eq_image]
    rfl
  rw [eN, eT, natCard_split [] _ _ (fun f => f ([] ++ [false]) = []), add_comm]
  congr 1
  · -- the root keeps its own label
    have e := Equiv.subtypeEquivRight (fun f => planted_iff (ρ := []) (c := false) hA hB
      (by decide) (f := f))
    rw [Nat.card_congr e, eTree, eLeaves]
    exact natCard_isLocalLabeling_image
      (movable_cons (prefixClosed_nodeAddrs (.node () l r)) (leafAddrs_subset (.node () l r)) false)
  · -- the root joins the extra tip's part
    rw [Nat.card_congr (plantedEquiv (ρ := []) (c := false) hA hB (by decide)), Nat.card_prod]
    have eSw : ∀ V : Finset (List Bool), insert ([] ++ [false])
        (V.image fun w => ([] ++ [false]) ++ true :: w) =
          (insert [] (V.map ⟨List.cons false, List.cons_injective⟩)).image
            (fun v => false :: swapHead v) := by
      intro V
      rw [Finset.image_insert, Finset.map_eq_image, Finset.image_image]
      rfl
    have eL : ∀ V : Finset (List Bool), insert ([] ++ [false])
        (V.image fun w => ([] ++ [false]) ++ false :: w) =
          (insert [] (V.map ⟨List.cons false, List.cons_injective⟩)).image (List.cons false) := by
      intro V
      rw [Finset.image_insert, eDouble]
      rfl
    rw [eL, eL, eSw, eSw]
    congr 1
    · exact natCard_isLocalLabeling_image
        (movable_cons (prefixClosed_plantedNodes l) (plantedTips_subset l) false)
    · exact natCard_isLocalLabeling_image
        (movable_consSwap (prefixClosed_plantedNodes r) (plantedTips_subset r))

/-! ### The counts -/

theorem card_admissiblePartitions_nil :
    #(admissiblePartitions (nodeAddrs (.nil : BinaryTree Unit))
      (leafAddrs (.nil : BinaryTree Unit))) = 1 := by
  rw [card_eq_natCard]
  exact natCard_eq_one_of_eq [] _

theorem card_admissiblePartitions_plantedNil :
    #(admissiblePartitions (plantedNodes .nil) (plantedTips .nil)) = 1 := by
  rw [card_planted_eq_natCard]
  exact natCard_eq_one_of_eq [] _

-- Proposition 1.
theorem card_admissiblePartitions_node (l r : BinaryTree Unit) :
    #(admissiblePartitions (nodeAddrs (.node () l r)) (leafAddrs (.node () l r))) =
      #(admissiblePartitions (nodeAddrs l) (leafAddrs l)) *
          #(admissiblePartitions (plantedNodes r) (plantedTips r)) +
        #(admissiblePartitions (nodeAddrs r) (leafAddrs r)) *
          #(admissiblePartitions (plantedNodes l) (plantedTips l)) := by
  simp only [card_eq_natCard, card_planted_eq_natCard, natCard_node]

-- Proposition 2.
theorem card_admissiblePartitions_plantedNode (l r : BinaryTree Unit) :
    #(admissiblePartitions (plantedNodes (.node () l r)) (plantedTips (.node () l r))) =
      #(admissiblePartitions (nodeAddrs (.node () l r)) (leafAddrs (.node () l r))) +
        #(admissiblePartitions (plantedNodes l) (plantedTips l)) *
          #(admissiblePartitions (plantedNodes r) (plantedTips r)) := by
  simp only [card_eq_natCard, card_planted_eq_natCard, natCard_planted_node]

/-- **Caterpillar trees.** A rooted binary tree (`BinaryTree Unit`, whose tips are its `nil`
leaves) is a caterpillar when each of its internal nodes has a tip as one of its two children; a
single tip is a caterpillar.

Source: M. D. Hall and C. Colijn (2019), Proposition 3, on the fully unbalanced tree `ℓₙ` with `n`
tips, also known as the caterpillar tree. -/
def IsCaterpillar : BinaryTree Unit → Prop
  | .nil => True
  | .node _ l r => (l = .nil ∧ IsCaterpillar r) ∨ (r = .nil ∧ IsCaterpillar l)

/-- **A postorder recursion with an operation count.** For a rooted binary tree `T`
(`BinaryTree Unit`, whose tips are its `nil` leaves), `postorderCounts T` is a computation in
`TimeM ℕ` returning a pair of natural numbers, computed in one postorder traversal: a tip returns
`(1, 1)`, and a node whose left and right subtrees return `(a, a')` and `(b, b')` returns
`(p, p + a' * b')`, where `p = a * b' + b * a'`. Cost model: each product and each sum of two
natural numbers costs one unit, and nothing else costs anything (pattern matching, the recursive
calls and building the pair are free); a tip costs nothing, and an internal node costs the five
operations it performs, the products `a * b'`, `b * a'` and `a' * b'` and two sums, on top of the
costs of its subtrees.

Source: M. D. Hall and C. Colijn (2019), section "Enumeration of Possible Transmission Trees" and
Figure 4, for computing the two numbers at each node from those at its children in a postorder
traversal; the operation count is not in the source. -/
def postorderCounts : BinaryTree Unit → TimeM ℕ (ℕ × ℕ)
  | .nil => pure (1, 1)
  | .node _ l r => do
    let x ← postorderCounts l
    let y ← postorderCounts r
    let p := x.1 * y.2 + y.1 * x.2
    ✓[5] pure (p, p + x.2 * y.2)

theorem ret_postorderCounts : ∀ T : BinaryTree Unit,
    (postorderCounts T).ret = (#(admissiblePartitions (nodeAddrs T) (leafAddrs T)),
      #(admissiblePartitions (plantedNodes T) (plantedTips T)))
  | .nil => by rw [card_admissiblePartitions_nil, card_admissiblePartitions_plantedNil]; rfl
  | .node () l r => by
    simp only [postorderCounts, TimeM.ret_bind, TimeM.ret_pure, ret_postorderCounts l,
      ret_postorderCounts r, card_admissiblePartitions_plantedNode,
      card_admissiblePartitions_node]

theorem time_postorderCounts : ∀ T : BinaryTree Unit,
    (postorderCounts T).time = 5 * (T.numLeaves - 1)
  | .nil => rfl
  | .node _ l r => by
    have hl := l.numLeaves_pos
    have hr := r.numLeaves_pos
    simp only [postorderCounts, TimeM.time_bind, TimeM.time_pure, TimeM.time_tick,
      time_postorderCounts l, time_postorderCounts r, BinaryTree.numLeaves]
    omega

private theorem card_caterpillar_succ : ∀ (T : BinaryTree Unit), IsCaterpillar T → ∀ n : ℕ,
    T.numLeaves = n + 1 →
      #(admissiblePartitions (nodeAddrs T) (leafAddrs T)) = Nat.fib (2 * n + 1) ∧
        #(admissiblePartitions (plantedNodes T) (plantedTips T)) = Nat.fib (2 * n + 2)
  | .nil, _, n, hn => by
    obtain rfl : n = 0 := by simp at hn; omega
    rw [card_admissiblePartitions_nil, card_admissiblePartitions_plantedNil]
    exact ⟨rfl, rfl⟩
  | .node _ l r, hT, n, hn => by
    have step : ∀ (a a' : ℕ) (m : ℕ), a = Nat.fib (2 * m + 1) → a' = Nat.fib (2 * m + 2) →
        a' + a = Nat.fib (2 * (m + 1) + 1) ∧
          a' + a + a' = Nat.fib (2 * (m + 1) + 2) := by
      intro a a' m ha ha'
      have f1 := Nat.fib_add_two (n := 2 * m + 1)
      have f2 := Nat.fib_add_two (n := 2 * m + 2)
      rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring,
        show 2 * m + 1 + 1 = 2 * m + 2 by ring] at f1
      rw [show 2 * m + 2 + 2 = 2 * (m + 1) + 2 by ring,
        show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring] at f2
      subst ha ha'
      constructor <;> omega
    rcases hT with ⟨rfl, hr⟩ | ⟨rfl, hl⟩
    · simp only [BinaryTree.numLeaves] at hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := r.numLeaves_pos; omega⟩
      obtain ⟨h1, h2⟩ := card_caterpillar_succ r hr m (by omega)
      obtain ⟨e1, e2⟩ := step _ _ m h1 h2
      rw [card_admissiblePartitions_plantedNode, card_admissiblePartitions_node,
        card_admissiblePartitions_nil, card_admissiblePartitions_plantedNil]
      constructor <;> [rw [← e1]; rw [← e2]] <;> ring
    · simp only [BinaryTree.numLeaves] at hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := l.numLeaves_pos; omega⟩
      obtain ⟨h1, h2⟩ := card_caterpillar_succ l hl m (by omega)
      obtain ⟨e1, e2⟩ := step _ _ m h1 h2
      rw [card_admissiblePartitions_plantedNode, card_admissiblePartitions_node,
        card_admissiblePartitions_nil, card_admissiblePartitions_plantedNil]
      constructor <;> [rw [← e1]; rw [← e2]] <;> ring

-- Proposition 3.
theorem card_admissiblePartitions_caterpillar {T : BinaryTree Unit} (hT : IsCaterpillar T)
    {n : ℕ} (hn : T.numLeaves = n) (h1 : 1 ≤ n) :
    #(admissiblePartitions (nodeAddrs T) (leafAddrs T)) = Nat.fib (2 * n - 1) ∧
      #(admissiblePartitions (plantedNodes T) (plantedTips T)) = Nat.fib (2 * n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 2 by ring]
  exact card_caterpillar_succ T hT m hn


/-- **Counting transmission trees compatible with a phylogeny.** Let `T` be a rooted binary tree
(`BinaryTree Unit`, whose tips are its `nil` leaves) with nodes `nodeAddrs T` and tips
`leafAddrs T`, and let `𝒫(T)` be its admissible partitions (`admissiblePartitions`): the partitions
of its nodes in which every part contains exactly one tip and induces a connected subgraph of `T`.
Let `T*` be `T` with one extra tip attached to its root by a new edge, viewed as an unrooted tree:
its nodes `plantedNodes T` are those of `T`, moved one step down below the extra tip, which has the
empty address, and its tips `plantedTips T` are those of `T` and the extra tip; `𝒫(T*)` is defined
in the same way. Then:
* a single tip has `|𝒫(T)| = |𝒫(T*)| = 1`;
* (Hall and Colijn 2019, Propositions 1 and 2) if `T` has at least two tips, so that `T` is a root
  with left subtree `l` and right subtree `r`, then `|𝒫(T)| = |𝒫(l)| |𝒫(r*)| + |𝒫(r)| |𝒫(l*)|` and
  `|𝒫(T*)| = |𝒫(T)| + |𝒫(l*)| |𝒫(r*)|`;
* the postorder traversal `postorderCounts`, a computation in `TimeM ℕ`, returns
  `(|𝒫(T)|, |𝒫(T*)|)` as its value (`.ret`), and its cost (`.time`), in which each product and each
  sum counts as one arithmetic operation (three products and two sums at each internal node, none
  at a tip), is exactly `5 (n - 1)` on a tree with `n` tips, which has `n - 1` internal nodes;
* (Hall and Colijn 2019, Proposition 3) if `T` is a caterpillar (`IsCaterpillar`: every internal
  node has a tip as a child) with `n ≥ 1` tips, then `|𝒫(T)| = F_{2n-1}` and `|𝒫(T*)| = F_{2n}`,
  where `F` is `Nat.fib` (`F₁ = F₂ = 1`); in particular a caterpillar with `10` tips has `4181`
  admissible partitions.

Under complete sampling, one sample per host and a complete bottleneck at transmission, an
admissible partition is read as a transmission tree compatible with `T`, the part of a host being
the set of lineages present in that host.

Source: M. D. Hall and C. Colijn (2019), section "Enumeration of Possible Transmission Trees": the
single-tip counts, Propositions 1 and 2, the computation of both counts by a postorder traversal
(without an operation count), Proposition 3 and the count `4181` for the caterpillar with 10 tips;
the reading of admissible partitions as transmission trees follows M. Hall, M. Woolhouse and
A. Rambaut (2015), as Hall and Colijn do. -/
theorem card_admissiblePartitions_formulas :
    #(admissiblePartitions (nodeAddrs (.nil : BinaryTree Unit))
        (leafAddrs (.nil : BinaryTree Unit))) = 1 ∧
      #(admissiblePartitions (plantedNodes .nil) (plantedTips .nil)) = 1 ∧
      (∀ l r : BinaryTree Unit,
        #(admissiblePartitions (nodeAddrs (.node () l r)) (leafAddrs (.node () l r))) =
            #(admissiblePartitions (nodeAddrs l) (leafAddrs l)) *
                #(admissiblePartitions (plantedNodes r) (plantedTips r)) +
              #(admissiblePartitions (nodeAddrs r) (leafAddrs r)) *
                #(admissiblePartitions (plantedNodes l) (plantedTips l)) ∧
          #(admissiblePartitions (plantedNodes (.node () l r)) (plantedTips (.node () l r))) =
            #(admissiblePartitions (nodeAddrs (.node () l r)) (leafAddrs (.node () l r))) +
              #(admissiblePartitions (plantedNodes l) (plantedTips l)) *
                #(admissiblePartitions (plantedNodes r) (plantedTips r))) ∧
      (∀ T : BinaryTree Unit,
        (postorderCounts T).ret = (#(admissiblePartitions (nodeAddrs T) (leafAddrs T)),
          #(admissiblePartitions (plantedNodes T) (plantedTips T))) ∧
        (postorderCounts T).time = 5 * (T.numLeaves - 1)) ∧
      (∀ (T : BinaryTree Unit) (n : ℕ), IsCaterpillar T → T.numLeaves = n → 1 ≤ n →
        #(admissiblePartitions (nodeAddrs T) (leafAddrs T)) = Nat.fib (2 * n - 1) ∧
          #(admissiblePartitions (plantedNodes T) (plantedTips T)) = Nat.fib (2 * n)) ∧
      (∀ T : BinaryTree Unit, IsCaterpillar T → T.numLeaves = 10 →
        #(admissiblePartitions (nodeAddrs T) (leafAddrs T)) = 4181) := by
  refine ⟨card_admissiblePartitions_nil, card_admissiblePartitions_plantedNil,
    fun l r => ⟨card_admissiblePartitions_node l r, card_admissiblePartitions_plantedNode l r⟩,
    fun T => ⟨ret_postorderCounts T, time_postorderCounts T⟩,
    fun T n hT hn h1 => card_admissiblePartitions_caterpillar hT hn h1, fun T hT hn => ?_⟩
  rw [(card_admissiblePartitions_caterpillar hT hn (by norm_num)).1]
  rfl

end Domains.Biology.Epidemiology.TransmissionTrees
