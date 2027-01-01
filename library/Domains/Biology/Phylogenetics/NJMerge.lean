/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.NeighborJoiningRobustness
public import Mathlib.Logic.Relation
import CSLibExt.Bioinformatics.Phylogenetics.TreeBridge

/-!
# NJMerge reconstructs the true tree on nearly additive input

This file proves `returns_trueTree`: Molloy and Warnow's Theorem 3. Let `D` be a dissimilarity
whose error against the path-length metric of a binary tree is below half its shortest branch,
and let every constraint tree agree with that tree. Then every reachable NJMerge prefix
extends to a completed run, and every completed run returns exactly the internal-edge splits
of the true tree, whatever order is used among tied admissible pairs.

E. K. Molloy and T. Warnow, *Statistically consistent divide-and-conquer pipelines for
phylogeny estimation using NJMerge*, Algorithms for Molecular Biology 14 (2019), 14,
Definitions 1–2 and Theorem 3, <https://doi.org/10.1186/s13015-019-0151-x>.

Constraint topologies are stored by both sides of every edge split. Restriction intersects
these sides with the retained labels, discards empty and full sides, and identifies duplicates;
this encodes taking the spanning subtree and suppressing degree-two vertices. Equality of
these split systems is leaf-label-preserving isomorphism. A constraint with at most one label
has the unique topology with no splits, allowing the constraints to shrink during a run.

As in `NeighborJoining.NJRun`, joined leaves are clusters of original taxa, and output
topology is recorded by the clusters formed before at most three leaves remain. The updates
reuse `initialDist`, `qCriterion` and `joinDist`. The correctness conclusion has the same
split formulation as `njRun_splits_of_abs_sub_lt` (Atteson's theorem).

## Proof outline

Every NJMerge run is a run of unconstrained neighbor joining. By Atteson's theorem
(`njRun_splits_of_abs_sub_lt`), applied to a completion of the unconstrained run, a pair
minimizing the Q-criterion joins into a side of an edge of the true tree, so the clusters stay
sides of the tree. The constraints stay restrictions of the true tree to the current clusters:
a constraint's leaves are the clusters meeting its original leaf set, and its splits are the
restrictions of the sides of the edges. A minimizing pair is therefore admissible. Its union is
a side, so no nontrivial split of a constraint separates it. After relabeling, any two
constraints are restrictions of the restriction of the true tree to the union of their
leaves. That restriction is realized by a binary tree, through the splits-equivalence theorem
and the maximality of binary split systems. Hence the first admissible pair in Q order
minimizes Q over all pairs, every NJMerge step is a neighbor-joining step, a completed
NJMerge run is a completed neighbor-joining run, and a step is available while at least four
clusters remain. Binaryness, disjointness and covering of the constraints, and the attainment
of the minimum branch length, are not needed.
-/

@[expose] public section

namespace WantedExt.Biology.NJMergeWanted

open Finset Cslib.Bioinformatics.Phylogenetics.NeighborJoining
open Cslib.Bioinformatics.Phylogenetics

/-- A constraint's leaf set and the sides of all its edge splits, in both orientations. -/
abbrev Constraint (α : Type*) := Finset α × Finset (Finset α)

/-- Realizability by an unrooted binary tree, including the unique topology on zero or one
label. Larger trees use the existing `IsBinaryPhylogeneticTree` model. -/
def IsBinaryConstraint {α : Type*} [DecidableEq α] (T : Constraint α) : Prop := by
  classical
  exact (T.1.card ≤ 1 ∧ T.2 = ∅) ∨
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (ι : {x // x ∈ T.1} → Fin n),
      IsBinaryPhylogeneticTree G ι ∧
      ∀ A, A ∈ T.2 ↔ ∃ a b, G.Adj a b ∧ A = (side G ι a b).image Subtype.val

/-- Restrict a split system to `R`, removing empty and full sides and duplicate splits. -/
def restrictSplits {α : Type*} [DecidableEq α] (R : Finset α)
    (B : Finset (Finset α)) : Finset (Finset α) :=
  (B.image (fun A => A ∩ R)).filter (fun A => A.Nonempty ∧ A ≠ R)

/-- Compatibility of two partially overlapping constraint trees: a binary supertree on the
union of their leaf sets restricts to exactly each constraint's topology. -/
def Compatible {α : Type*} [DecidableEq α] (T U : Constraint α) : Prop :=
  ∃ B, IsBinaryConstraint (T.1 ∪ U.1, B) ∧
    restrictSplits T.1 B = T.2 ∧ restrictSplits U.1 B = U.2

/-- Replace either joined leaf by their union cluster in every constraint, suppressing the
resulting degree-two vertices through the split representation. -/
def relabel {X : Type*} [DecidableEq X] (T : Constraint (Finset X))
    (a b : Finset X) : Constraint (Finset X) :=
  let f := fun c => if c = a ∨ c = b then a ∪ b else c
  let R := T.1.image f
  (R, (T.2.image (fun A => A.image f)).filter (fun A => A.Nonempty ∧ A ≠ R))

/-- The current leaves, dissimilarity, formed clusters, and relabeled constraint trees. -/
structure State (X : Type*) (k : ℕ) where
  clusters : Finset (Finset X)
  distance : Finset X → Finset X → ℝ
  formed : Finset (Finset X)
  constraints : Fin k → Constraint (Finset X)

/-- The two NJMerge acceptance tests: no internal split of a common constraint separates
the pair (they are siblings), and after relabeling every pair of constraints is compatible. -/
def Admissible {X : Type*} [DecidableEq X] {k : ℕ} (t : State X k)
    (a b : Finset X) : Prop :=
  (∀ i, a ∈ (t.constraints i).1 → b ∈ (t.constraints i).1 →
    ∀ A ∈ (t.constraints i).2, 2 ≤ A.card → 2 ≤ ((t.constraints i).1 \ A).card →
      (a ∈ A ↔ b ∈ A)) ∧
  ∀ i j, i ≠ j → Compatible (relabel (t.constraints i) a b)
    (relabel (t.constraints j) a b)

/-- One NJMerge iteration: take the first admissible pair in increasing Q order, allowing
arbitrary ordering of ties, perform the Saitou–Nei update, and relabel every constraint. -/
inductive Step {X : Type*} [DecidableEq X] {k : ℕ} : State X k → State X k → Prop
  | join (t : State X k) (a b : Finset X)
      (hcard : 4 ≤ t.clusters.card) (ha : a ∈ t.clusters) (hb : b ∈ t.clusters)
      (hab : a ≠ b) (haccept : Admissible t a b)
      (hmin : ∀ a' ∈ t.clusters, ∀ b' ∈ t.clusters, a' ≠ b' → Admissible t a' b' →
        qCriterion t.clusters t.distance a b ≤ qCriterion t.clusters t.distance a' b') :
      Step t
        ⟨insert (a ∪ b) ((t.clusters.erase a).erase b), joinDist t.distance a b,
          insert (a ∪ b) t.formed, fun i => relabel (t.constraints i) a b⟩

/-- Initialize the distance and constraints on singleton clusters of the original taxa. -/
def initialState {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (D : X → X → ℝ) (T : Fin k → Constraint X) : State X k :=
  ⟨univ.image (fun x => {x}), initialDist D, ∅,
    fun i => ((T i).1.image (fun x => {x}),
      (T i).2.image (fun A => A.image (fun x => {x})))⟩

/-- Every state reached by finitely many NJMerge iterations, including the initial state. -/
def Run {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (D : X → X → ℝ) (T : Fin k → Constraint X) (t : State X k) : Prop :=
  Relation.ReflTransGen Step (initialState D T) t

/-! ### Building binary trees from split systems -/

/-- `A` and `B` are compatible as splits of `L`: disjoint, nested, or covering `L`. -/
private def Cpt {α : Type*} [DecidableEq α] (L A B : Finset α) : Prop :=
  Disjoint A B ∨ A ⊆ B ∨ B ⊆ A ∨ A ∪ B = L

/-- Two sides of edges of a tree are compatible splits. -/
private lemma cpt_side {Y V : Type*} [Fintype Y] [DecidableEq Y] {G : SimpleGraph V}
    {ι : Y → V} (hG : G.IsTree) {a b c e : V} (hab : G.Adj a b) (hce : G.Adj c e) :
    Cpt univ (side G ι a b) (side G ι c e) := by
  rcases side_compat (ι := ι) hG hab hce with h | h | h | h
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [side_swap hG hab] at h
    ext z
    simp only [mem_union, mem_univ, iff_true]
    by_cases hz : z ∈ side G ι a b
    · exact Or.inl hz
    · exact Or.inr (h (mem_sdiff.mpr ⟨mem_univ _, hz⟩))
  · refine Or.inr (Or.inr (Or.inl ?_))
    rw [side_swap hG hab, side_swap hG hce] at h
    intro z hz
    by_contra hz'
    exact (mem_sdiff.mp (h (mem_sdiff.mpr ⟨mem_univ _, hz'⟩))).2 hz
  · exact Or.inr (Or.inl h)
  · left
    rw [side_swap hG hce] at h
    rw [disjoint_left]
    intro z hz hz'
    exact (mem_sdiff.mp (h hz)).2 hz'

/-- A split compatible with every member of a binary split system containing the trivial
splits belongs to it. -/
private lemma mem_of_cpt {Y : Type*} [Fintype Y] [DecidableEq Y] {F : Finset (Finset Y)}
    (h1 : ∀ A ∈ F, A.Nonempty) (h4 : ∀ y, univ \ {y} ∈ F)
    (h5 : ∀ A ∈ F, 2 ≤ A.card → ∃ A₁ ∈ F, ∃ A₂ ∈ F, Disjoint A₁ A₂ ∧ A = A₁ ∪ A₂)
    {S : Finset Y} (hS : S.Nonempty) (hSu : S ≠ univ) (hc : ∀ A ∈ F, Cpt univ S A) :
    S ∈ F := by
  obtain ⟨r, hr⟩ : ∃ r, r ∉ S := by
    by_contra h
    push Not at h
    exact hSu (eq_univ_of_forall h)
  have hne : (F.filter fun A => r ∉ A ∧ S ⊆ A).Nonempty := by
    refine ⟨univ \ {r}, mem_filter.mpr ⟨h4 r, by simp, fun z hz => ?_⟩⟩
    simp only [mem_sdiff, mem_univ, mem_singleton, true_and]
    rintro rfl
    exact hr hz
  obtain ⟨A, hA, hmin⟩ := exists_min_image _ card hne
  rw [mem_filter] at hA
  obtain ⟨hAF, hrA, hSA⟩ := hA
  by_cases hEq : S = A
  · exact hEq ▸ hAF
  obtain ⟨s, hs⟩ := hS
  obtain ⟨t, htA, htS⟩ : ∃ t ∈ A, t ∉ S := by
    by_contra h
    push Not at h
    exact hEq (Subset.antisymm hSA h)
  have h2 : 2 ≤ A.card := by
    have hsub : ({s, t} : Finset Y) ⊆ A := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hSA hs
      · rw [mem_singleton.mp hz]
        exact htA
    have hst : s ≠ t := by
      rintro rfl
      exact htS hs
    have := card_le_card hsub
    rwa [card_pair hst] at this
  obtain ⟨A₁, h1F, A₂, h2F, hd, hU⟩ := h5 A hAF h2
  have key : ∀ B ∈ F, B ⊆ A → B ≠ A → Disjoint S B ∨ B ⊆ S := by
    intro B hB hBA hBne
    rcases hc B hB with h | h | h | h
    · exact Or.inl h
    · exfalso
      have h3 := hmin B (mem_filter.mpr ⟨hB, fun hr' => hrA (hBA hr'), h⟩)
      have h4 := card_lt_card (ssubset_of_subset_of_ne hBA hBne)
      omega
    · exact Or.inr h
    · exfalso
      have : r ∈ S ∪ B := h ▸ mem_univ r
      rcases mem_union.mp this with h' | h'
      · exact hr h'
      · exact hrA (hBA h')
  have hA1 : A₁ ⊆ A := hU ▸ subset_union_left
  have hA2 : A₂ ⊆ A := hU ▸ subset_union_right
  have hne1 : A₁ ≠ A := by
    intro h
    obtain ⟨z, hz⟩ := h1 A₂ h2F
    exact disjoint_left.mp hd (h ▸ hA2 hz) hz
  have hne2 : A₂ ≠ A := by
    intro h
    obtain ⟨z, hz⟩ := h1 A₁ h1F
    exact disjoint_left.mp hd hz (h ▸ hA1 hz)
  have hsA := hSA hs
  rw [hU, mem_union] at hsA
  rcases key A₁ h1F hA1 hne1 with k1 | k1 <;> rcases key A₂ h2F hA2 hne2 with k2 | k2
  · rcases hsA with h | h
    · exact absurd h (disjoint_left.mp k1 hs)
    · exact absurd h (disjoint_left.mp k2 hs)
  · have : S = A₂ := Subset.antisymm (fun z hz => by
      have := hSA hz
      rw [hU, mem_union] at this
      exact this.resolve_left (disjoint_left.mp k1 hz)) k2
    exact this ▸ h2F
  · have : S = A₁ := Subset.antisymm (fun z hz => by
      have := hSA hz
      rw [hU, mem_union] at this
      exact this.resolve_right (disjoint_left.mp k2 hz)) k1
    exact this ▸ h1F
  · exact absurd (Subset.antisymm hSA (hU ▸ union_subset k1 k2)) hEq

/-- A binary compatible split system with the trivial splits on a finite type with at least
two taxa is the split system of a binary phylogenetic tree. -/
private lemma exists_tree_of_binary {Y : Type} [Fintype Y] [DecidableEq Y]
    (hY : 1 < Fintype.card Y) {F : Finset (Finset Y)} (h1 : ∀ A ∈ F, A.Nonempty ∧ A ≠ univ)
    (h2 : ∀ A ∈ F, ∀ B ∈ F, Cpt univ A B) (h4 : ∀ y, univ \ {y} ∈ F)
    (h5 : ∀ A ∈ F, 2 ≤ A.card → ∃ A₁ ∈ F, ∃ A₂ ∈ F, Disjoint A₁ A₂ ∧ A = A₁ ∪ A₂) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (ι : Y → V),
      IsBinaryPhylogeneticTree G ι ∧ ∀ A, A ∈ F ↔ ∃ a b, G.Adj a b ∧ A = side G ι a b := by
  have hne : ∀ A ∈ F, A.Nonempty ∧ Aᶜ.Nonempty := by
    intro A hA
    refine ⟨(h1 A hA).1, ?_⟩
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at h
    exact (h1 A hA).2 h
  have hcomp : ∀ A ∈ F, ∀ B ∈ F, Splits.Compatible A B := by
    intro A hA B hB
    rcases h2 A hA B hB with h | h | h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl (disjoint_left.mpr fun z hz hz' => ?_))
      exact (mem_compl.mp hz') (h hz)
    · refine Or.inr (Or.inr (Or.inl (disjoint_left.mpr fun z hz hz' => ?_)))
      exact (mem_compl.mp hz) (h hz')
    · refine Or.inr (Or.inr (Or.inr (disjoint_left.mpr fun z hz hz' => ?_)))
      have : z ∈ A ∪ B := h ▸ mem_univ z
      rcases mem_union.mp this with h' | h'
      · exact (mem_compl.mp hz) h'
      · exact (mem_compl.mp hz') h'
  obtain ⟨T, hT⟩ := (Splits.splits_equivalence hY F hne).mpr hcomp
  have hB := TreeBridge.isBinaryPhylogeneticTree_of_unrooted T
  have hF : ∀ A ∈ F, ∃ a b, T.G.Adj a b ∧ A = side T.G (fun x => (T.label x : T.V)) a b := by
    intro A hA
    have := hT hA
    simp only [Splits.edgeSplits, mem_image, mem_filter] at this
    obtain ⟨⟨p, v⟩, ⟨_, hpv⟩, he⟩ := this
    exact ⟨v, p, hpv.symm, by rw [← he, TreeBridge.edgeSide_eq_side T hpv]⟩
  refine ⟨T.V, T.fintype, T.G, T.decRel, fun x => (T.label x : T.V), hB, fun A =>
    ⟨hF A, ?_⟩⟩
  rintro ⟨a, b, hab, rfl⟩
  refine mem_of_cpt (fun A hA => (h1 A hA).1) h4 h5 (side_nonempty hB hab) ?_ ?_
  · intro h
    have := side_nonempty hB hab.symm
    rw [side_swap hB.1 hab, h, sdiff_self] at this
    exact not_nonempty_empty this
  · intro A hA
    obtain ⟨c, e, hce, rfl⟩ := hF A hA
    exact cpt_side hB.1 hab hce

/-- A binary phylogenetic tree can be moved to the vertex type `Fin n` without changing the
sides of its edges. -/
private lemma exists_fin_tree {Y V : Type*} [Fintype Y] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ι : Y → V} (h : IsBinaryPhylogeneticTree G ι) :
    ∃ (n : ℕ) (G' : SimpleGraph (Fin n)) (ι' : Y → Fin n),
      (∀ [DecidableRel G'.Adj], IsBinaryPhylogeneticTree G' ι') ∧
      ∀ A, (∃ a b, G'.Adj a b ∧ A = side G' ι' a b) ↔ ∃ a b, G.Adj a b ∧ A = side G ι a b := by
  classical
  let σ := Fintype.equivFin V
  let φ := SimpleGraph.Iso.map σ G
  have hadj : ∀ x y, (G.map σ).Adj (σ x) (σ y) ↔ G.Adj x y := fun x y => φ.map_adj_iff
  have hside : ∀ a b, side (G.map σ) (σ ∘ ι) (σ a) (σ b) = side G ι a b := by
    intro a b
    ext z
    simp only [side, mem_filter, mem_univ, true_and, Function.comp]
    let ψ : G.deleteEdges {s(a, b)} ≃g (G.map σ).deleteEdges {s(σ a, σ b)} :=
      { σ with
        map_rel_iff' := by
          intro x y
          simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
            hadj, Sym2.eq_iff, EmbeddingLike.apply_eq_iff_eq] }
    exact SimpleGraph.Iso.reachable_iff (φ := ψ)
  refine ⟨Fintype.card V, G.map σ, σ ∘ ι, fun {inst} => ?_, fun A => ?_⟩
  · refine ⟨φ.isTree_iff.mp h.1, σ.injective.comp h.2.1, fun v => ?_, fun v hv => ?_⟩
    · obtain ⟨u, rfl⟩ := σ.surjective v
      have hd : (G.map σ).degree (σ u) = G.degree u := φ.degree_eq u
      rw [hd, h.2.2.1 u]
      exact ⟨fun ⟨y, hy⟩ => ⟨y, by simp [hy]⟩, fun ⟨y, hy⟩ => ⟨y, σ.injective hy⟩⟩
    · obtain ⟨u, rfl⟩ := σ.surjective v
      have hd : (G.map σ).degree (σ u) = G.degree u := φ.degree_eq u
      rw [hd]
      exact h.2.2.2 u fun ⟨y, hy⟩ => hv ⟨y, by simp [hy]⟩
  · constructor
    · rintro ⟨a', b', hab, rfl⟩
      obtain ⟨a, rfl⟩ := σ.surjective a'
      obtain ⟨b, rfl⟩ := σ.surjective b'
      exact ⟨a, b, (hadj a b).mp hab, hside a b⟩
    · rintro ⟨a, b, hab, rfl⟩
      exact ⟨σ a, σ b, (hadj a b).mpr hab, (hside a b).symm⟩

/-- A binary compatible split system on a finite set `L` of labels (stored with both
orientations, without the empty and full sides), containing the trivial splits, is a binary
constraint. -/
private lemma isBinaryConstraint_of {α : Type*} [DecidableEq α] {L : Finset α}
    {B : Finset (Finset α)} (h0 : ∀ A ∈ B, A ⊆ L) (h1 : ∀ A ∈ B, A.Nonempty ∧ A ≠ L)
    (h2 : ∀ A ∈ B, ∀ A' ∈ B, Cpt L A A') (h4 : 2 ≤ L.card → ∀ c ∈ L, L \ {c} ∈ B)
    (h5 : ∀ A ∈ B, 2 ≤ A.card → ∃ A₁ ∈ B, ∃ A₂ ∈ B, Disjoint A₁ A₂ ∧ A = A₁ ∪ A₂) :
    IsBinaryConstraint (L, B) := by
  classical
  unfold IsBinaryConstraint
  by_cases hL : L.card ≤ 1
  · refine Or.inl ⟨hL, eq_empty_of_forall_notMem fun A hA => ?_⟩
    obtain ⟨hne, hAL⟩ := h1 A hA
    exact hAL (eq_of_subset_of_card_le (h0 A hA) (hL.trans (one_le_card.mpr hne)))
  push Not at hL
  right
  let e := Fintype.equivFin {x // x ∈ L}
  let emb : Fin (Fintype.card {x // x ∈ L}) → α := fun i => (e.symm i).1
  have hemb : Function.Injective emb := fun i j hij => e.symm.injective (Subtype.ext hij)
  have hembL : ∀ i, emb i ∈ L := fun i => (e.symm i).2
  have hembe : ∀ y, emb (e y) = y.1 := fun y => by simp [emb]
  let toF : Finset α → Finset (Fin (Fintype.card {x // x ∈ L})) := fun A =>
    univ.filter fun i => emb i ∈ A
  have hmem : ∀ A i, i ∈ toF A ↔ emb i ∈ A := fun A i => by simp [toF]
  have hback : ∀ A ⊆ L, (toF A).image emb = A := by
    intro A hA
    ext z
    simp only [mem_image, hmem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hz
      exact ⟨e ⟨z, hA hz⟩, by rw [hembe]; exact hz, hembe _⟩
  have hcard : ∀ A ⊆ L, (toF A).card = A.card := by
    intro A hA
    conv_rhs => rw [← hback A hA]
    rw [card_image_of_injective _ hemb]
  let F := B.image toF
  have hY : 1 < Fintype.card (Fin (Fintype.card {x // x ∈ L})) := by
    rw [Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨V, _, G, _, ι, hT, hFside⟩ := exists_tree_of_binary hY (F := F)
    (by
      simp only [F, mem_image]
      rintro _ ⟨A, hA, rfl⟩
      obtain ⟨⟨z, hz⟩, hAL⟩ := h1 A hA
      refine ⟨⟨e ⟨z, h0 A hA hz⟩, (hmem _ _).mpr (by rw [hembe]; exact hz)⟩, fun h => hAL ?_⟩
      refine Subset.antisymm (h0 A hA) fun z hz => ?_
      have : e ⟨z, hz⟩ ∈ toF A := h ▸ mem_univ _
      rw [hmem, hembe] at this
      exact this)
    (by
      simp only [F, mem_image]
      rintro _ ⟨A, hA, rfl⟩ _ ⟨A', hA', rfl⟩
      rcases h2 A hA A' hA' with h | h | h | h
      · exact Or.inl (disjoint_left.mpr fun i hi hi' =>
          disjoint_left.mp h ((hmem _ _).mp hi) ((hmem _ _).mp hi'))
      · exact Or.inr (Or.inl fun i hi => (hmem _ _).mpr (h ((hmem _ _).mp hi)))
      · exact Or.inr (Or.inr (Or.inl fun i hi => (hmem _ _).mpr (h ((hmem _ _).mp hi))))
      · refine Or.inr (Or.inr (Or.inr (eq_univ_of_forall fun i => ?_)))
        have : emb i ∈ A ∪ A' := h ▸ hembL i
        rw [mem_union, ← hmem, ← hmem] at this
        exact mem_union.mpr this)
    (by
      intro i
      refine mem_image.mpr ⟨L \ {emb i}, h4 hL _ (hembL i), ?_⟩
      ext j
      simp only [hmem, mem_sdiff, mem_singleton, mem_univ, true_and, hembL, hemb.eq_iff])
    (by
      simp only [F, mem_image]
      rintro _ ⟨A, hA, rfl⟩ h2A
      rw [hcard A (h0 A hA)] at h2A
      obtain ⟨A₁, hA₁, A₂, hA₂, hd, hU⟩ := h5 A hA h2A
      refine ⟨toF A₁, ⟨A₁, hA₁, rfl⟩, toF A₂, ⟨A₂, hA₂, rfl⟩, ?_, ?_⟩
      · exact disjoint_left.mpr fun i hi hi' =>
          disjoint_left.mp hd ((hmem _ _).mp hi) ((hmem _ _).mp hi')
      · ext i
        simp only [hmem, mem_union, hU])
  let ι₀ : {x // x ∈ L} → V := ι ∘ e
  have hT₀ : IsBinaryPhylogeneticTree G ι₀ := by
    refine ⟨hT.1, hT.2.1.comp e.injective, fun v => ?_, fun v hv => hT.2.2.2 v ?_⟩
    · rw [hT.2.2.1 v]
      exact ⟨fun ⟨i, hi⟩ => ⟨e.symm i, by simp [ι₀, hi]⟩, fun ⟨y, hy⟩ => ⟨e y, hy⟩⟩
    · rintro ⟨i, rfl⟩
      exact hv ⟨e.symm i, by simp [ι₀]⟩
  have hside₀ : ∀ a b, (side G ι₀ a b).image Subtype.val = (side G ι a b).image emb := by
    intro a b
    ext z
    simp only [side, mem_image, mem_filter, mem_univ, true_and, ι₀, Function.comp]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e y, hy, hembe y⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨e.symm i, by simpa using hi, rfl⟩
  obtain ⟨n, G', ι', hT', hside'⟩ := exists_fin_tree hT₀
  refine ⟨n, G', ι', by convert hT', fun A => ⟨fun hA => ?_, ?_⟩⟩
  · obtain ⟨a, b, hab, hab'⟩ := (hFside (toF A)).mp (mem_image_of_mem _ hA)
    obtain ⟨a', b', hab'', he⟩ := (hside' _).mpr ⟨a, b, hab, rfl⟩
    refine ⟨a', b', hab'', ?_⟩
    rw [← he, hside₀, ← hab', hback A (h0 A hA)]
  · rintro ⟨a', b', hab, rfl⟩
    obtain ⟨a, b, hab₀, he⟩ := (hside' _).mp ⟨a', b', hab, rfl⟩
    obtain ⟨A₀, hA₀, hA₀e⟩ := mem_image.mp ((hFside _).mpr ⟨a, b, hab₀, rfl⟩)
    rw [he, hside₀, ← hA₀e, hback A₀ (h0 A₀ hA₀)]
    exact hA₀

/-! ### Clusters that are sides of the true tree -/

/-- The clusters `P` are sides of edges of the tree and pairwise disjoint. -/
private def IsPart {X V : Type*} [Fintype X] (G : SimpleGraph V) (ι : X → V)
    (P : Finset (Finset X)) : Prop :=
  (∀ c ∈ P, ∃ u v, G.Adj u v ∧ side G ι u v = c) ∧
    ∀ c ∈ P, ∀ c' ∈ P, c ≠ c' → Disjoint c c'

/-- `A` is a nontrivial restriction to the clusters `R` of the side of an edge, keeping the
clusters inside the side. -/
private def IsCanon {X V : Type*} [Fintype X] (G : SimpleGraph V) (ι : X → V)
    (R A : Finset (Finset X)) : Prop :=
  ∃ u v, G.Adj u v ∧ (∀ c, c ∈ A ↔ c ∈ R ∧ c ⊆ side G ι u v) ∧ A.Nonempty ∧ A ≠ R

/-- `A` is a nontrivial restriction to the clusters `R` of the side of an edge, keeping the
clusters that meet the side within the taxa `S`. -/
private def IsMeet {X V : Type*} [Fintype X] (G : SimpleGraph V) (ι : X → V)
    (S : Finset X) (R A : Finset (Finset X)) : Prop :=
  ∃ u v, G.Adj u v ∧ (∀ c, c ∈ A ↔ c ∈ R ∧ ∃ x ∈ c, x ∈ S ∧ x ∈ side G ι u v) ∧
    A.Nonempty ∧ A ≠ R

private lemma IsPart.nonempty {X V : Type*} [Fintype X] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ι : X → V} (hT : IsBinaryPhylogeneticTree G ι)
    {P : Finset (Finset X)} (hP : IsPart G ι P) {c : Finset X} (hc : c ∈ P) : c.Nonempty := by
  obtain ⟨u, v, huv, rfl⟩ := hP.1 c hc
  exact side_nonempty hT huv

private lemma IsPart.eq_of_mem {X V : Type*} [Fintype X] {G : SimpleGraph V} {ι : X → V}
    {P : Finset (Finset X)} (hP : IsPart G ι P) {c c' : Finset X} (hc : c ∈ P) (hc' : c' ∈ P)
    {z : X} (hz : z ∈ c) (hz' : z ∈ c') : c = c' := by
  by_contra hne
  exact disjoint_left.mp (hP.2 c hc c' hc' hne) hz hz'

private lemma IsPart.eq_of_subset {X V : Type*} [Fintype X] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ι : X → V} (hT : IsBinaryPhylogeneticTree G ι)
    {P : Finset (Finset X)} (hP : IsPart G ι P) {c c' : Finset X} (hc : c ∈ P) (hc' : c' ∈ P)
    (h : c ⊆ c') : c = c' := by
  obtain ⟨z, hz⟩ := hP.nonempty hT hc
  exact hP.eq_of_mem hc hc' hz (h hz)

private lemma IsPart.cpt {X V : Type*} [Fintype X] [DecidableEq X] {G : SimpleGraph V}
    {ι : X → V} (hG : G.IsTree) {P : Finset (Finset X)} (hP : IsPart G ι P) {c : Finset X}
    (hc : c ∈ P) {u v : V} (huv : G.Adj u v) : Cpt univ c (side G ι u v) := by
  obtain ⟨u', v', h', rfl⟩ := hP.1 c hc
  exact cpt_side hG h' huv

/-- A cluster meeting a side without lying inside it leaves every other cluster disjoint from
the side, or inside it. -/
private lemma IsPart.straddle {X V : Type*} [Fintype X] {G : SimpleGraph V}
    {ι : X → V} (hG : G.IsTree) {P : Finset (Finset X)} (hP : IsPart G ι P) {c₀ : Finset X}
    (hc₀ : c₀ ∈ P) {u v : V} (huv : G.Adj u v) (h1 : ¬ Disjoint c₀ (side G ι u v))
    (h2 : ¬ c₀ ⊆ side G ι u v) :
    (∀ c ∈ P, c ≠ c₀ → Disjoint c (side G ι u v)) ∨
      (∀ c ∈ P, c ≠ c₀ → c ⊆ side G ι u v) := by
  classical
  rcases hP.cpt hG hc₀ huv with h | h | h | h
  · exact absurd h h1
  · exact absurd h h2
  · exact Or.inl fun c hc hne => disjoint_of_subset_right h (hP.2 c hc c₀ hc₀ hne)
  · refine Or.inr fun c hc hne z hz => ?_
    have : z ∈ c₀ ∪ side G ι u v := h ▸ mem_univ z
    exact (mem_union.mp this).resolve_left (disjoint_left.mp (hP.2 c hc c₀ hc₀ hne) hz)

/-- The complement side of the edge of a cluster keeps the other clusters. -/
private lemma IsPart.mem_compl_iff {X V : Type*} [Fintype X] [DecidableEq X] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ι : X → V} (hT : IsBinaryPhylogeneticTree G ι)
    {P : Finset (Finset X)} (hP : IsPart G ι P) {c c₀ : Finset X} (hc : c ∈ P)
    (hc₀ : c₀ ∈ P) : c ⊆ univ \ c₀ ↔ c ≠ c₀ := by
  constructor
  · rintro hsub rfl
    obtain ⟨z, hz⟩ := hP.nonempty hT hc
    exact (mem_sdiff.mp (hsub hz)).2 hz
  · intro hne z hz
    exact mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp (hP.2 c hc c₀ hc₀ hne) hz⟩

/-- On pairwise disjoint edge-side clusters that all meet `S`, keeping clusters that meet
a side within `S` and keeping clusters inside a side give the same nontrivial splits. -/
private lemma isMeet_iff_isCanon {X V : Type*} [Fintype X] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ι : X → V} (hT : IsBinaryPhylogeneticTree G ι)
    {P R : Finset (Finset X)} (hP : IsPart G ι P) (hR : R ⊆ P) {S : Finset X}
    (hS : ∀ c ∈ R, ∃ x ∈ c, x ∈ S) {A : Finset (Finset X)} :
    IsMeet G ι S R A ↔ IsCanon G ι R A := by
  classical
  have key : ∀ u v, (∀ c ∈ P, Disjoint c (side G ι u v) ∨ c ⊆ side G ι u v) →
      ∀ c ∈ R, ((∃ x ∈ c, x ∈ S ∧ x ∈ side G ι u v) ↔ c ⊆ side G ι u v) := by
    intro u v hns c hc
    constructor
    · rintro ⟨x, hx, -, hxs⟩
      exact (hns c (hR hc)).resolve_left (not_disjoint_iff.mpr ⟨x, hx, hxs⟩)
    · intro hsub
      obtain ⟨x, hx, hxS⟩ := hS c hc
      exact ⟨x, hx, hxS, hsub hx⟩
  have hmeet : ∀ c ∈ R, ∀ s : Finset X, c ⊆ s → ∃ x ∈ c, x ∈ S ∧ x ∈ s := by
    intro c hc s hsub
    obtain ⟨x, hx, hxS⟩ := hS c hc
    exact ⟨x, hx, hxS, hsub hx⟩
  have hsubR : ∀ A : Finset (Finset X), A ⊆ R → A ≠ R → ∃ c ∈ R, c ∉ A := by
    intro A hAR hne
    by_contra h
    push Not at h
    exact hne (Subset.antisymm hAR h)
  constructor
  · rintro ⟨u, v, huv, hA, hne, hAR⟩
    by_cases hns : ∀ c ∈ P, Disjoint c (side G ι u v) ∨ c ⊆ side G ι u v
    · refine ⟨u, v, huv, fun c => ?_, hne, hAR⟩
      rw [hA]
      exact ⟨fun ⟨hc, h⟩ => ⟨hc, (key u v hns c hc).mp h⟩,
        fun ⟨hc, h⟩ => ⟨hc, (key u v hns c hc).mpr h⟩⟩
    push Not at hns
    obtain ⟨c₀, hc₀, h1, h2⟩ := hns
    obtain ⟨u₀, v₀, h₀, hs₀⟩ := hP.1 c₀ hc₀
    rcases hP.straddle hT.1 hc₀ huv h1 h2 with hd | hsub
    · have hA0 : ∀ c ∈ A, c = c₀ := by
        intro c hcA
        obtain ⟨hc, x, hx, -, hxs⟩ := (hA c).mp hcA
        by_contra hne'
        exact disjoint_left.mp (hd c (hR hc) hne') hx hxs
      obtain ⟨c₁, hc₁⟩ := hne
      have hc₀A : c₀ ∈ A := hA0 c₁ hc₁ ▸ hc₁
      refine ⟨u₀, v₀, h₀, fun c => ⟨fun hcA => ?_, fun ⟨hc, hsub⟩ => ?_⟩, ⟨c₀, hc₀A⟩, hAR⟩
      · rw [hA0 c hcA, hs₀]
        exact ⟨((hA c₀).mp hc₀A).1, subset_rfl⟩
      · rw [hs₀] at hsub
        rw [hP.eq_of_subset hT (hR hc) hc₀ hsub]
        exact hc₀A
    · have hRA : ∀ c ∈ R, c ≠ c₀ → c ∈ A := fun c hc hne' =>
        (hA c).mpr ⟨hc, hmeet c hc _ (hsub c (hR hc) hne')⟩
      obtain ⟨c₁, hc₁R, hc₁A⟩ := hsubR A (fun c hc => ((hA c).mp hc).1) hAR
      have hc₁ : c₁ = c₀ := by
        by_contra hne'
        exact hc₁A (hRA c₁ hc₁R hne')
      subst hc₁
      have hsw : side G ι v₀ u₀ = univ \ c₁ := by rw [side_swap hT.1 h₀, hs₀]
      refine ⟨v₀, u₀, h₀.symm, fun c => ?_, hne, hAR⟩
      rw [hsw]
      constructor
      · intro hcA
        have hc := ((hA c).mp hcA).1
        exact ⟨hc, (hP.mem_compl_iff hT (hR hc) hc₀).mpr fun h => hc₁A (h ▸ hcA)⟩
      · rintro ⟨hc, hsub'⟩
        exact hRA c hc ((hP.mem_compl_iff hT (hR hc) hc₀).mp hsub')
  · rintro ⟨u, v, huv, hA, hne, hAR⟩
    by_cases hns : ∀ c ∈ P, Disjoint c (side G ι u v) ∨ c ⊆ side G ι u v
    · refine ⟨u, v, huv, fun c => ?_, hne, hAR⟩
      rw [hA]
      exact ⟨fun ⟨hc, h⟩ => ⟨hc, (key u v hns c hc).mpr h⟩,
        fun ⟨hc, h⟩ => ⟨hc, (key u v hns c hc).mp h⟩⟩
    push Not at hns
    obtain ⟨c₀, hc₀, h1, h2⟩ := hns
    obtain ⟨u₀, v₀, h₀, hs₀⟩ := hP.1 c₀ hc₀
    rcases hP.straddle hT.1 hc₀ huv h1 h2 with hd | hsub
    · exfalso
      obtain ⟨c, hcA⟩ := hne
      obtain ⟨hc, hcs⟩ := (hA c).mp hcA
      by_cases hcc : c = c₀
      · exact h2 (hcc ▸ hcs)
      · obtain ⟨z, hz⟩ := hP.nonempty hT (hR hc)
        exact disjoint_left.mp (hd c (hR hc) hcc) hz (hcs hz)
    · have hRA : ∀ c ∈ R, c ≠ c₀ → c ∈ A := fun c hc hne' =>
        (hA c).mpr ⟨hc, hsub c (hR hc) hne'⟩
      obtain ⟨c₁, hc₁R, hc₁A⟩ := hsubR A (fun c hc => ((hA c).mp hc).1) hAR
      have hc₁ : c₁ = c₀ := by
        by_contra hne'
        exact hc₁A (hRA c₁ hc₁R hne')
      subst hc₁
      have hsw : side G ι v₀ u₀ = univ \ c₁ := by rw [side_swap hT.1 h₀, hs₀]
      refine ⟨v₀, u₀, h₀.symm, fun c => ?_, hne, hAR⟩
      rw [hsw]
      constructor
      · intro hcA
        have hc := ((hA c).mp hcA).1
        exact ⟨hc, hmeet c hc _ ((hP.mem_compl_iff hT (hR hc) hc₀).mpr
          fun h => hc₁A (h ▸ hcA))⟩
      · rintro ⟨hc, x, hx, -, hxs⟩
        refine hRA c hc fun h => ?_
        subst h
        exact (mem_sdiff.mp hxs).2 hx

/-- Restricting the canonical splits of `L` to `R ⊆ L` gives the canonical splits of `R`. -/
private lemma mem_restrictSplits_iff {X V : Type*} [Fintype X] [DecidableEq X]
    {G : SimpleGraph V} {ι : X → V} {R L : Finset (Finset X)} (hRL : R ⊆ L)
    {B : Finset (Finset (Finset X))} (hB : ∀ A, A ∈ B ↔ IsCanon G ι L A)
    (A : Finset (Finset X)) : A ∈ restrictSplits R B ↔ IsCanon G ι R A := by
  classical
  unfold restrictSplits
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨A₀, hA₀, rfl⟩, hne, hAR⟩
    obtain ⟨u, v, huv, hA, -, -⟩ := (hB A₀).mp hA₀
    refine ⟨u, v, huv, fun c => ?_, hne, hAR⟩
    rw [mem_inter, hA]
    exact ⟨fun ⟨⟨_, h⟩, hc⟩ => ⟨hc, h⟩, fun ⟨hc, h⟩ => ⟨⟨hRL hc, h⟩, hc⟩⟩
  · rintro ⟨u, v, huv, hA, hne, hAR⟩
    refine ⟨⟨L.filter fun c => c ⊆ side G ι u v, (hB _).mpr ⟨u, v, huv, fun c => by
      rw [mem_filter], ?_, ?_⟩, ?_⟩, hne, hAR⟩
    · obtain ⟨c, hc⟩ := hne
      obtain ⟨hcR, hcs⟩ := (hA c).mp hc
      exact ⟨c, mem_filter.mpr ⟨hRL hcR, hcs⟩⟩
    · intro h
      apply hAR
      refine Subset.antisymm (fun c hc => ((hA c).mp hc).1) fun c hc => (hA c).mpr ⟨hc, ?_⟩
      have : c ∈ L.filter fun c => c ⊆ side G ι u v := by
        rw [h]
        exact hRL hc
      exact (mem_filter.mp this).2
    · ext c
      rw [mem_inter, mem_filter, hA]
      exact ⟨fun ⟨⟨_, h⟩, hc⟩ => ⟨hc, h⟩, fun ⟨hc, h⟩ => ⟨⟨hRL hc, h⟩, hc⟩⟩

/-- The canonical splits of pairwise disjoint edge sides form a binary constraint. -/
private lemma isBinaryConstraint_canon {X V : Type*} [Fintype X] [DecidableEq X] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ι : X → V} (hT : IsBinaryPhylogeneticTree G ι)
    {P L : Finset (Finset X)} (hP : IsPart G ι P) (hL : L ⊆ P)
    {B : Finset (Finset (Finset X))} (hB : ∀ A, A ∈ B ↔ IsCanon G ι L A) :
    IsBinaryConstraint (L, B) := by
  classical
  have hsubL : ∀ A ∈ B, A ⊆ L := by
    intro A hA c hc
    obtain ⟨u, v, -, h, -, -⟩ := (hB A).mp hA
    exact ((h c).mp hc).1
  -- clusters inside a side contained in a cluster
  have hin : ∀ c₀ ∈ P, ∀ s : Finset X, s ⊆ c₀ → ¬ c₀ ⊆ s → ∀ c ∈ P, ¬ c ⊆ s := by
    intro c₀ hc₀ s hs hns c hc hcs
    have := hP.eq_of_subset hT hc hc₀ (hcs.trans hs)
    exact hns (this ▸ hcs)
  refine isBinaryConstraint_of hsubL (fun A hA => ?_) (fun A hA A' hA' => ?_) ?_ ?_
  · obtain ⟨_, _, _, _, hne, hAL⟩ := (hB A).mp hA
    exact ⟨hne, hAL⟩
  · obtain ⟨u, v, huv, h, -, -⟩ := (hB A).mp hA
    obtain ⟨u', v', huv', h', -, -⟩ := (hB A').mp hA'
    rcases cpt_side (ι := ι) hT.1 huv huv' with hs | hs | hs | hs
    · refine Or.inl (disjoint_left.mpr fun c hc hc' => ?_)
      obtain ⟨hcL, hcs⟩ := (h c).mp hc
      obtain ⟨-, hcs'⟩ := (h' c).mp hc'
      obtain ⟨z, hz⟩ := hP.nonempty hT (hL hcL)
      exact disjoint_left.mp hs (hcs hz) (hcs' hz)
    · refine Or.inr (Or.inl fun c hc => ?_)
      obtain ⟨hcL, hcs⟩ := (h c).mp hc
      exact (h' c).mpr ⟨hcL, hcs.trans hs⟩
    · refine Or.inr (Or.inr (Or.inl fun c hc => ?_))
      obtain ⟨hcL, hcs⟩ := (h' c).mp hc
      exact (h c).mpr ⟨hcL, hcs.trans hs⟩
    · by_cases hex : ∃ c ∈ L, c ∉ A ∧ c ∉ A'
      · obtain ⟨c, hcL, hcA, hcA'⟩ := hex
        have hcs : ¬ c ⊆ side G ι u v := fun hh => hcA ((h c).mpr ⟨hcL, hh⟩)
        have hcs' : ¬ c ⊆ side G ι u' v' := fun hh => hcA' ((h' c).mpr ⟨hcL, hh⟩)
        have hcover : ∀ s t : Finset X, s ∪ t = univ → Disjoint c s → c ⊆ t := by
          intro s t hst hd z hz
          have : z ∈ s ∪ t := hst ▸ mem_univ z
          exact (mem_union.mp this).resolve_left (disjoint_left.mp hd hz)
        rcases hP.cpt hT.1 (hL hcL) huv with k | k | k | k
        · exact absurd (hcover _ _ hs k) hcs'
        · exact absurd k hcs
        · refine Or.inr (Or.inl fun c' hc' => ?_)
          obtain ⟨hc'L, hc's⟩ := (h c').mp hc'
          exact absurd hc's (hin c (hL hcL) _ k hcs c' (hL hc'L))
        · rcases hP.cpt hT.1 (hL hcL) huv' with k' | k' | k' | k'
          · exact absurd (hcover _ _ ((union_comm (side G ι u' v') (side G ι u v)).trans hs) k') hcs
          · exact absurd k' hcs'
          · refine Or.inr (Or.inr (Or.inl fun c' hc' => ?_))
            obtain ⟨hc'L, hc's⟩ := (h' c').mp hc'
            exact absurd hc's (hin c (hL hcL) _ k' hcs' c' (hL hc'L))
          · refine Or.inr (Or.inl fun c' hc' => ?_)
            obtain ⟨hc'L, -⟩ := (h c').mp hc'
            have hne : c' ≠ c := fun hh => hcA (hh ▸ hc')
            refine (h' c').mpr ⟨hc'L, fun z hz => ?_⟩
            have : z ∈ c ∪ side G ι u' v' := k' ▸ mem_univ z
            exact (mem_union.mp this).resolve_left
              (disjoint_left.mp (hP.2 c' (hL hc'L) c (hL hcL) hne) hz)
      · push Not at hex
        refine Or.inr (Or.inr (Or.inr (Subset.antisymm (union_subset (hsubL A hA)
          (hsubL A' hA')) fun c hc => ?_)))
        by_cases hcA : c ∈ A
        · exact mem_union_left _ hcA
        · exact mem_union_right _ (hex c hc hcA)
  · intro hL2 c hc
    obtain ⟨u, v, huv, hs⟩ := hP.1 c (hL hc)
    refine (hB _).mpr ⟨v, u, huv.symm, fun c' => ?_, ?_, ?_⟩
    · rw [side_swap hT.1 huv, hs, mem_sdiff, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (hP.mem_compl_iff hT (hL h1) (hL hc)).mpr h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (hP.mem_compl_iff hT (hL h1) (hL hc)).mp h2⟩
    · rw [← card_pos, card_sdiff_of_subset (singleton_subset_iff.mpr hc), card_singleton]
      omega
    · intro h
      have : c ∈ L \ {c} := by
        rw [h]
        exact hc
      simp at this
  · -- binary decomposition, by strong induction on the size of the side
    suffices H : ∀ n, ∀ u v, G.Adj u v → (side G ι u v).card = n →
        ∀ A : Finset (Finset X), (∀ c, c ∈ A ↔ c ∈ L ∧ c ⊆ side G ι u v) → A ≠ L →
        2 ≤ A.card → ∃ A₁ ∈ B, ∃ A₂ ∈ B, Disjoint A₁ A₂ ∧ A = A₁ ∪ A₂ by
      intro A hA h2
      obtain ⟨u, v, huv, h, -, hAL⟩ := (hB A).mp hA
      exact H _ u v huv rfl A h hAL h2
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u v huv hn A hA hAL h2
      -- `A` has two distinct clusters
      have h1 : ∀ c₀ : Finset X, ¬ ∀ c ∈ A, c = c₀ := by
        intro c₀ h
        have : A ⊆ {c₀} := fun c hc => mem_singleton.mpr (h c hc)
        have := card_le_card this
        rw [card_singleton] at this
        omega
      by_cases hu : u ∈ Set.range ι
      · obtain ⟨x, rfl⟩ := hu
        refine absurd (fun c hc => ?_) (h1 {x})
        obtain ⟨hcL, hcs⟩ := (hA c).mp hc
        rw [side_leaf hT huv] at hcs
        exact (subset_singleton_iff.mp hcs).resolve_left
          (nonempty_iff_ne_empty.mp (hP.nonempty hT (hL hcL)))
      obtain ⟨c₁, c₂, hu₁, hu₂, -, -, -, hd, hU⟩ := side_eq_union hT hu huv
      have hs₁ : side G ι c₁ u ⊆ side G ι u v := hU ▸ subset_union_left
      have hs₂ : side G ι c₂ u ⊆ side G ι u v := hU ▸ subset_union_right
      have hcontain : ∀ c ∈ P, c ⊆ side G ι u v → ∀ a, G.Adj a u →
          side G ι a u ⊆ side G ι u v → ¬ Disjoint c (side G ι a u) →
          ¬ c ⊆ side G ι a u → side G ι a u ⊆ c := by
        intro c hc hcs a hau hsub hnd hns
        rcases hP.cpt hT.1 hc hau with k | k | k | k
        · exact absurd k hnd
        · exact absurd k hns
        · exact k
        · exfalso
          obtain ⟨z, hz⟩ := side_nonempty hT huv.symm
          rw [side_swap hT.1 huv] at hz
          have : z ∈ c ∪ side G ι a u := k ▸ mem_univ z
          rcases mem_union.mp this with h' | h'
          · exact (mem_sdiff.mp hz).2 (hcs h')
          · exact (mem_sdiff.mp hz).2 (hsub h')
      have hsplit : ∀ c ∈ A, c ⊆ side G ι c₁ u ∨ c ⊆ side G ι c₂ u := by
        intro c hc
        obtain ⟨hcL, hcs⟩ := (hA c).mp hc
        by_contra hcon
        push Not at hcon
        obtain ⟨n₁, n₂⟩ := hcon
        have hor : ∀ s t : Finset X, side G ι u v = s ∪ t → ¬ c ⊆ t → ¬ Disjoint c s := by
          intro s t hst hnt hdis
          refine hnt fun z hz => ?_
          have := hcs hz
          rw [hst, mem_union] at this
          exact this.resolve_left (disjoint_left.mp hdis hz)
        have k₁ := hcontain c (hL hcL) hcs c₁ hu₁.symm hs₁ (hor _ _ hU n₂) n₁
        have k₂ := hcontain c (hL hcL) hcs c₂ hu₂.symm hs₂
          (hor _ _ (hU.trans (union_comm _ _)) n₁) n₂
        refine h1 c fun c' hc' => ?_
        obtain ⟨hc'L, hc's⟩ := (hA c').mp hc'
        exact hP.eq_of_subset hT (hL hc'L) (hL hcL)
          (hc's.trans (hU ▸ union_subset k₁ k₂))
      let A₁ := L.filter fun c => c ⊆ side G ι c₁ u
      let A₂ := L.filter fun c => c ⊆ side G ι c₂ u
      have hA₁ : ∀ c, c ∈ A₁ ↔ c ∈ L ∧ c ⊆ side G ι c₁ u := fun c => mem_filter
      have hA₂ : ∀ c, c ∈ A₂ ↔ c ∈ L ∧ c ⊆ side G ι c₂ u := fun c => mem_filter
      have hAU : A = A₁ ∪ A₂ := by
        ext c
        rw [mem_union, hA₁, hA₂]
        constructor
        · intro hc
          have hcL := ((hA c).mp hc).1
          rcases hsplit c hc with h | h
          · exact Or.inl ⟨hcL, h⟩
          · exact Or.inr ⟨hcL, h⟩
        · rintro (⟨hcL, h⟩ | ⟨hcL, h⟩)
          · exact (hA c).mpr ⟨hcL, h.trans hs₁⟩
          · exact (hA c).mpr ⟨hcL, h.trans hs₂⟩
      have hdA : Disjoint A₁ A₂ := by
        refine disjoint_left.mpr fun c hc hc' => ?_
        obtain ⟨hcL, h⟩ := (hA₁ c).mp hc
        obtain ⟨-, h'⟩ := (hA₂ c).mp hc'
        obtain ⟨z, hz⟩ := hP.nonempty hT (hL hcL)
        exact disjoint_left.mp hd (h hz) (h' hz)
      have hcard : ∀ a b, side G ι u v = side G ι a u ∪ side G ι b u →
          Disjoint (side G ι a u) (side G ι b u) → G.Adj u a →
          (side G ι b u).card < n := by
        intro a b hab hdab hua
        rw [← hn, hab, card_union_of_disjoint hdab]
        have := (side_nonempty hT hua.symm).card_pos
        omega
      have hneL : ∀ A' : Finset (Finset X), A' ⊆ A → A' ≠ L := by
        intro A' hA' h
        exact hAL (Subset.antisymm (fun c hc => ((hA c).mp hc).1) (h ▸ hA'))
      by_cases he₁ : A₁ = ∅
      · rw [he₁, empty_union] at hAU
        exact ih _ (hcard c₁ c₂ hU hd hu₁) c₂ u hu₂.symm rfl A (hAU ▸ hA₂) hAL h2
      by_cases he₂ : A₂ = ∅
      · rw [he₂, union_empty] at hAU
        exact ih _ (hcard c₂ c₁ (hU.trans (union_comm _ _)) hd.symm hu₂) c₁ u hu₁.symm rfl A
          (hAU ▸ hA₁) hAL h2
      refine ⟨A₁, (hB _).mpr ⟨c₁, u, hu₁.symm, hA₁, nonempty_iff_ne_empty.mpr he₁,
        hneL _ (hAU ▸ subset_union_left)⟩, A₂, (hB _).mpr ⟨c₂, u, hu₂.symm, hA₂,
        nonempty_iff_ne_empty.mpr he₂, hneL _ (hAU ▸ subset_union_right)⟩, hdA, hAU⟩

/-! ### Relabeled constraints -/

/-- The constraint `C` with original leaf set `S` is the restriction of the true tree to the
current clusters `P`: its leaves are the clusters meeting `S`, and its splits keep, for each
edge, the clusters meeting the side within `S`. -/
private def ConsInv {X V : Type*} [Fintype X] (G : SimpleGraph V) (ι : X → V)
    (P : Finset (Finset X)) (S : Finset X) (C : Constraint (Finset X)) : Prop :=
  (∀ c, c ∈ C.1 ↔ c ∈ P ∧ ∃ x ∈ c, x ∈ S) ∧ ∀ A, A ∈ C.2 ↔ IsMeet G ι S C.1 A

/-- The initial constraints are restrictions of the true tree to the singletons. -/
private lemma consInv_init {X V : Type*} [Fintype X] [DecidableEq X] {G : SimpleGraph V}
    {ι : X → V} {T : Constraint X}
    (hagrees : ∀ A, A ∈ T.2 ↔ ∃ a b, G.Adj a b ∧
      A = side G ι a b ∩ T.1 ∧ A.Nonempty ∧ A ≠ T.1) :
    ConsInv G ι (univ.image fun x => {x}) T.1
      (T.1.image (fun x => {x}), T.2.image (fun A => A.image (fun x => {x}))) := by
  have hinj : Function.Injective (Finset.image (fun x : X => ({x} : Finset X))) :=
    image_injective singleton_injective
  refine ⟨fun c => ?_, fun A => ?_⟩
  · simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, x, mem_singleton_self x, hx⟩
    · rintro ⟨⟨x, rfl⟩, y, hy, hyS⟩
      rw [mem_singleton.mp hy] at hyS
      exact ⟨x, hyS, rfl⟩
  · simp only [mem_image]
    constructor
    · rintro ⟨A₁, hA₁, rfl⟩
      obtain ⟨u, v, huv, rfl, hne, hS⟩ := (hagrees A₁).mp hA₁
      refine ⟨u, v, huv, fun c => ?_, hne.image _, fun h => hS (hinj h)⟩
      simp only [mem_image, mem_inter]
      constructor
      · rintro ⟨x, ⟨hxs, hxS⟩, rfl⟩
        exact ⟨⟨x, hxS, rfl⟩, x, mem_singleton_self x, hxS, hxs⟩
      · rintro ⟨⟨x, hxS, rfl⟩, y, hy, -, hys⟩
        rw [mem_singleton.mp hy] at hys
        exact ⟨x, ⟨hys, hxS⟩, rfl⟩
    · rintro ⟨u, v, huv, hA, hne, hAR⟩
      have hA' : A = (side G ι u v ∩ T.1).image fun x => {x} := by
        ext c
        rw [hA]
        simp only [mem_image, mem_inter]
        constructor
        · rintro ⟨⟨x, hxS, rfl⟩, y, hy, -, hys⟩
          rw [mem_singleton.mp hy] at hys
          exact ⟨x, ⟨hys, hxS⟩, rfl⟩
        · rintro ⟨x, ⟨hxs, hxS⟩, rfl⟩
          exact ⟨⟨x, hxS, rfl⟩, x, mem_singleton_self x, hxS, hxs⟩
      refine ⟨_, (hagrees _).mpr ⟨u, v, huv, rfl, ?_, fun h => hAR ?_⟩, hA'.symm⟩
      · obtain ⟨c, hc⟩ := hne
        rw [hA'] at hc
        obtain ⟨x, hx, -⟩ := mem_image.mp hc
        exact ⟨x, hx⟩
      · rw [hA', h]

/-- Relabeling preserves the description of a constraint as a restriction of the true tree. -/
private lemma consInv_relabel {X V : Type*} [Fintype X] [DecidableEq X] {G : SimpleGraph V}
    {ι : X → V} {P : Finset (Finset X)} {S : Finset X} {C : Constraint (Finset X)}
    (hC : ConsInv G ι P S C) {a b : Finset X} (ha : a ∈ P) (hb : b ∈ P) :
    ConsInv G ι (insert (a ∪ b) ((P.erase a).erase b)) S (relabel C a b) := by
  classical
  let f : Finset X → Finset X := fun c => if c = a ∨ c = b then a ∪ b else c
  have hfa : f a = a ∪ b := ite_eq_left (Or.inl rfl)
  have hfb : f b = a ∪ b := ite_eq_left (Or.inr rfl)
  have hsub : ∀ c, c ⊆ f c := by
    intro c
    by_cases h : c = a ∨ c = b
    · simp only [f, ite_eq_left h]
      rcases h with rfl | rfl
      · exact subset_union_left
      · exact subset_union_right
    · simp only [f, ite_eq_right h, subset_rfl]
  have h1 : (relabel C a b).1 = C.1.image f := rfl
  have h2 : ∀ A, A ∈ (relabel C a b).2 ↔
      (∃ A₀ ∈ C.2, A₀.image f = A) ∧ A.Nonempty ∧ A ≠ C.1.image f := by
    intro A
    simp only [relabel, mem_filter, mem_image]
    rfl
  -- the image of a cluster meeting a set of taxa comes from a cluster of `C` meeting it
  have hback : ∀ (Q : X → Prop) c, c ∈ C.1.image f → (∃ x ∈ c, x ∈ S ∧ Q x) →
      ∃ c₀ ∈ C.1, (∃ x ∈ c₀, x ∈ S ∧ Q x) ∧ f c₀ = c := by
    intro Q c hc hQ
    obtain ⟨c₀, hc₀, rfl⟩ := mem_image.mp hc
    by_cases h : c₀ = a ∨ c₀ = b
    · obtain ⟨x, hx, hxS, hxQ⟩ := hQ
      simp only [f, ite_eq_left h, mem_union] at hx
      rcases hx with hx | hx
      · exact ⟨a, (hC.1 a).mpr ⟨ha, x, hx, hxS⟩, ⟨x, hx, hxS, hxQ⟩, by
          rw [hfa]; simp only [f, ite_eq_left h]⟩
      · exact ⟨b, (hC.1 b).mpr ⟨hb, x, hx, hxS⟩, ⟨x, hx, hxS, hxQ⟩, by
          rw [hfb]; simp only [f, ite_eq_left h]⟩
    · exact ⟨c₀, hc₀, by simpa only [f, ite_eq_right h] using hQ, rfl⟩
  have hR : ∀ c, c ∈ C.1.image f ↔ c ∈ insert (a ∪ b) ((P.erase a).erase b) ∧
      ∃ x ∈ c, x ∈ S := by
    intro c
    rw [mem_insert, mem_erase, mem_erase]
    constructor
    · intro hc
      obtain ⟨c₀, hc₀, rfl⟩ := mem_image.mp hc
      obtain ⟨hc₀P, x, hx, hxS⟩ := (hC.1 c₀).mp hc₀
      refine ⟨?_, x, hsub c₀ hx, hxS⟩
      by_cases h : c₀ = a ∨ c₀ = b
      · simp only [f, ite_eq_left h, true_or]
      · push Not at h
        simp only [f, ite_eq_right (not_or.mpr h)]
        exact Or.inr ⟨h.2, h.1, hc₀P⟩
    · rintro ⟨hc, hS⟩
      obtain ⟨c₀, hc₀, -, hfc⟩ := hback (fun _ => True) c (by
        rcases hc with rfl | ⟨hcb, hca, hcP⟩
        · obtain ⟨x, hx, hxS⟩ := hS
          rcases mem_union.mp hx with hx | hx
          · exact mem_image.mpr ⟨a, (hC.1 a).mpr ⟨ha, x, hx, hxS⟩, hfa⟩
          · exact mem_image.mpr ⟨b, (hC.1 b).mpr ⟨hb, x, hx, hxS⟩, hfb⟩
        · refine mem_image.mpr ⟨c, (hC.1 c).mpr ⟨hcP, hS⟩, ?_⟩
          simp only [f, ite_eq_right (not_or.mpr ⟨hca, hcb⟩)]) (by
        obtain ⟨x, hx, hxS⟩ := hS
        exact ⟨x, hx, hxS, trivial⟩)
      exact hfc ▸ mem_image_of_mem f hc₀
  refine ⟨fun c => h1 ▸ hR c, fun A => ?_⟩
  rw [h2, h1]
  -- images of restricted sides
  have key : ∀ u v (A₀ : Finset (Finset X)),
      (∀ c, c ∈ A₀ ↔ c ∈ C.1 ∧ ∃ x ∈ c, x ∈ S ∧ x ∈ side G ι u v) →
      ∀ c, c ∈ A₀.image f ↔ c ∈ C.1.image f ∧ ∃ x ∈ c, x ∈ S ∧ x ∈ side G ι u v := by
    intro u v A₀ hA₀ c
    constructor
    · intro hc
      obtain ⟨c₀, hc₀, rfl⟩ := mem_image.mp hc
      obtain ⟨hc₀C, x, hx, hxS, hxs⟩ := (hA₀ c₀).mp hc₀
      exact ⟨mem_image_of_mem f hc₀C, x, hsub c₀ hx, hxS, hxs⟩
    · rintro ⟨hc, hM⟩
      obtain ⟨c₀, hc₀, hM₀, rfl⟩ := hback (· ∈ side G ι u v) c hc hM
      exact mem_image_of_mem f ((hA₀ c₀).mpr ⟨hc₀, hM₀⟩)
  constructor
  · rintro ⟨⟨A₀, hA₀, rfl⟩, hne, hAR⟩
    obtain ⟨u, v, huv, hA, -, -⟩ := (hC.2 A₀).mp hA₀
    exact ⟨u, v, huv, key u v A₀ hA, hne, hAR⟩
  · rintro ⟨u, v, huv, hA, hne, hAR⟩
    let A₀ := C.1.filter fun c => ∃ x ∈ c, x ∈ S ∧ x ∈ side G ι u v
    have hA₀ : ∀ c, c ∈ A₀ ↔ c ∈ C.1 ∧ ∃ x ∈ c, x ∈ S ∧ x ∈ side G ι u v :=
      fun c => mem_filter
    have himg : A₀.image f = A := by
      ext c
      rw [key u v A₀ hA₀, hA]
    refine ⟨⟨A₀, (hC.2 A₀).mpr ⟨u, v, huv, hA₀, ?_, ?_⟩, himg⟩, hne, hAR⟩
    · obtain ⟨c, hc⟩ := hne
      rw [← himg] at hc
      obtain ⟨c₀, hc₀, -⟩ := mem_image.mp hc
      exact ⟨c₀, hc₀⟩
    · intro h
      apply hAR
      rw [← himg, h]

/-! ### Joining a cherry is admissible -/

/-- Joining two clusters whose union is a side keeps the clusters sides. -/
private lemma isPart_join {X V : Type*} [Fintype X] [DecidableEq X] {G : SimpleGraph V}
    {ι : X → V} {P : Finset (Finset X)} (hP : IsPart G ι P) {a b : Finset X} (ha : a ∈ P)
    (hb : b ∈ P) (hs : ∃ u v, G.Adj u v ∧ side G ι u v = a ∪ b) :
    IsPart G ι (insert (a ∪ b) ((P.erase a).erase b)) := by
  have hold : ∀ c ∈ (P.erase a).erase b, c ∈ P ∧ Disjoint (a ∪ b) c := by
    intro c hc
    obtain ⟨hcb, hca, hcP⟩ := mem_erase.mp hc |>.imp_right mem_erase.mp |> fun ⟨h1, h2, h3⟩ =>
      (⟨h1, h2, h3⟩ : c ≠ b ∧ c ≠ a ∧ c ∈ P)
    exact ⟨hcP, disjoint_union_left.mpr ⟨hP.2 a ha c hcP (Ne.symm hca),
      hP.2 b hb c hcP (Ne.symm hcb)⟩⟩
  refine ⟨fun c hc => ?_, fun c hc c' hc' hne => ?_⟩
  · rcases mem_insert.mp hc with rfl | hc
    · exact hs
    · exact hP.1 c (hold c hc).1
  · rcases mem_insert.mp hc with rfl | hc <;> rcases mem_insert.mp hc' with rfl | hc'
    · exact absurd rfl hne
    · exact (hold c' hc').2
    · exact (hold c hc).2.symm
    · exact hP.2 c (hold c hc).1 c' (hold c' hc').1 hne

/-- Two clusters whose union is a side are siblings in every restriction of the tree. -/
private lemma sibling {X V : Type*} [Fintype X] [DecidableEq X] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ι : X → V} (hT : IsBinaryPhylogeneticTree G ι)
    {P R : Finset (Finset X)} (hP : IsPart G ι P) (hR : R ⊆ P) {a b : Finset X} (ha : a ∈ R)
    (hb : b ∈ R) (hab : a ≠ b) {u₀ v₀ : V} (h₀ : G.Adj u₀ v₀) (hs : side G ι u₀ v₀ = a ∪ b)
    {A : Finset (Finset X)} (hA : IsCanon G ι R A) (h2 : 2 ≤ A.card) (h2' : 2 ≤ (R \ A).card)
    (haA : a ∈ A) : b ∈ A := by
  obtain ⟨u, v, huv, hA, -, -⟩ := hA
  have has : a ⊆ side G ι u v := ((hA a).mp haA).2
  by_contra hbA
  have hbs : ¬ b ⊆ side G ι u v := fun h => hbA ((hA b).mpr ⟨hb, h⟩)
  have hdab : Disjoint a b := hP.2 a (hR ha) b (hR hb) hab
  obtain ⟨za, hza⟩ := hP.nonempty hT (hR ha)
  -- either the complement of `A` is at most `{b}`, or `A` is at most `{a}`
  have hcompl : (∀ c ∈ R, c ≠ a → c ≠ b → c ⊆ side G ι u v) → False := by
    intro h
    have : R \ A ⊆ {b} := by
      intro c hc
      obtain ⟨hcR, hcA⟩ := mem_sdiff.mp hc
      by_contra hcb
      rw [mem_singleton] at hcb
      by_cases hca : c = a
      · exact hcA (hca ▸ haA)
      · exact hcA ((hA c).mpr ⟨hcR, h c hcR hca hcb⟩)
    have := card_le_card this
    rw [card_singleton] at this
    omega
  rcases hP.cpt hT.1 (hR hb) huv with k | k | k | k
  · rcases cpt_side (ι := ι) hT.1 h₀ huv with k' | k' | k' | k' <;> rw [hs] at k'
    · exact disjoint_left.mp k' (mem_union_left _ hza) (has hza)
    · exact hbs (subset_union_right.trans k')
    · have : A ⊆ {a} := by
        intro c hc
        obtain ⟨hcR, hcs⟩ := (hA c).mp hc
        obtain ⟨z, hz⟩ := hP.nonempty hT (hR hcR)
        have hz' := k' (hcs hz)
        rcases mem_union.mp hz' with hz' | hz'
        · exact mem_singleton.mpr (hP.eq_of_mem (hR hcR) (hR ha) hz hz')
        · exact absurd (hcs hz) (disjoint_left.mp k hz')
      have := card_le_card this
      rw [card_singleton] at this
      omega
    · refine hcompl fun c hcR hca hcb z hz => ?_
      have : z ∈ a ∪ b ∪ side G ι u v := k' ▸ mem_univ z
      rcases mem_union.mp this with h | h
      · rcases mem_union.mp h with h | h
        · exact absurd (hP.eq_of_mem (hR hcR) (hR ha) hz h) hca
        · exact absurd (hP.eq_of_mem (hR hcR) (hR hb) hz h) hcb
      · exact h
  · exact hbs k
  · exact disjoint_left.mp hdab hza (k (has hza))
  · refine hcompl fun c hcR _ hcb z hz => ?_
    have : z ∈ b ∪ side G ι u v := k ▸ mem_univ z
    rcases mem_union.mp this with h | h
    · exact absurd (hP.eq_of_mem (hR hcR) (hR hb) hz h) hcb
    · exact h

/-- In a state whose clusters are sides and whose constraints are restrictions of the true
tree, a pair of clusters whose union is a side passes both NJMerge tests. -/
private lemma admissible_of {X V : Type*} [Fintype X] [DecidableEq X] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ι : X → V} (hT : IsBinaryPhylogeneticTree G ι)
    {k : ℕ} {T : Fin k → Constraint X} {t : State X k} (hP : IsPart G ι t.clusters)
    (hC : ∀ i, ConsInv G ι t.clusters (T i).1 (t.constraints i)) {a b : Finset X}
    (ha : a ∈ t.clusters) (hb : b ∈ t.clusters) (hab : a ≠ b)
    (hs : ∃ u v, G.Adj u v ∧ side G ι u v = a ∪ b) : Admissible t a b := by
  classical
  obtain ⟨u₀, v₀, h₀, hs₀⟩ := hs
  have hRP : ∀ i, (t.constraints i).1 ⊆ t.clusters := fun i c hc => ((hC i).1 c |>.mp hc).1
  have hRS : ∀ i, ∀ c ∈ (t.constraints i).1, ∃ x ∈ c, x ∈ (T i).1 :=
    fun i c hc => ((hC i).1 c |>.mp hc).2
  refine ⟨fun i ha' hb' A hA h2 h2' => ?_, fun i j _ => ?_⟩
  · have hA' := (isMeet_iff_isCanon hT hP (hRP i) (hRS i)).mp (((hC i).2 A).mp hA)
    have h2'' : 2 ≤ ((t.constraints i).1 \ A).card := h2'
    exact ⟨sibling hT hP (hRP i) ha' hb' hab h₀ hs₀ hA' h2 h2'',
      sibling hT hP (hRP i) hb' ha' (Ne.symm hab) h₀ (hs₀.trans (union_comm _ _)) hA' h2 h2''⟩
  · have hP' := isPart_join hP ha hb ⟨u₀, v₀, h₀, hs₀⟩
    have hCi := consInv_relabel (hC i) ha hb
    have hCj := consInv_relabel (hC j) ha hb
    have hRi : (relabel (t.constraints i) a b).1 ⊆ insert (a ∪ b) ((t.clusters.erase a).erase b) :=
      fun c hc => ((hCi.1 c).mp hc).1
    have hRj : (relabel (t.constraints j) a b).1 ⊆ insert (a ∪ b) ((t.clusters.erase a).erase b) :=
      fun c hc => ((hCj.1 c).mp hc).1
    let L := (relabel (t.constraints i) a b).1 ∪ (relabel (t.constraints j) a b).1
    let B := L.powerset.filter fun A => IsCanon G ι L A
    have hB : ∀ A, A ∈ B ↔ IsCanon G ι L A := by
      intro A
      rw [mem_filter, mem_powerset]
      refine ⟨fun h => h.2, fun h => ⟨fun c hc => ?_, h⟩⟩
      obtain ⟨u, v, -, hA, -, -⟩ := h
      exact ((hA c).mp hc).1
    refine ⟨B, isBinaryConstraint_canon hT hP' (union_subset hRi hRj) hB, ?_, ?_⟩
    · ext A
      rw [mem_restrictSplits_iff subset_union_left hB, hCi.2 A,
        isMeet_iff_isCanon hT hP' hRi fun c hc => ((hCi.1 c).mp hc).2]
    · ext A
      rw [mem_restrictSplits_iff subset_union_right hB, hCj.2 A,
        isMeet_iff_isCanon hT hP' hRj fun c hc => ((hCj.1 c).mp hc).2]

/-! ### Runs of neighbor joining -/

/-- In a finite set of at least two elements, a function of pairs attains its minimum
over distinct pairs. -/
private lemma exists_min_pair {α : Type*} {S : Finset α} (hS : 2 ≤ S.card)
    (q : α → α → ℝ) : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      ∀ a' ∈ S, ∀ b' ∈ S, a' ≠ b' → q a b ≤ q a' b' := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hS
  have hne : ((S ×ˢ S).filter fun p => p.1 ≠ p.2).Nonempty :=
    ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab⟩⟩
  obtain ⟨⟨a₀, b₀⟩, h₀, hmin⟩ := exists_min_image _ (fun p => q p.1 p.2) hne
  obtain ⟨h₀S, h₀ne⟩ := mem_filter.mp h₀
  obtain ⟨ha₀, hb₀⟩ := mem_product.mp h₀S
  exact ⟨a₀, ha₀, b₀, hb₀, h₀ne, fun a' ha' b' hb' hab' =>
    hmin (a', b') (mem_filter.mpr ⟨mem_product.mpr ⟨ha', hb'⟩, hab'⟩)⟩

/-- Joining two distinct clusters strictly decreases the number of clusters. -/
private lemma card_join_lt {X : Type*} [DecidableEq X] {S : Finset (Finset X)} {a b : Finset X}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    (insert (a ∪ b) ((S.erase a).erase b)).card < S.card := by
  have h1 := card_insert_le (a ∪ b) ((S.erase a).erase b)
  have h2 := card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hab, hb⟩)
  have h3 := card_erase_of_mem ha
  have h4 := card_pos.mpr ⟨a, ha⟩
  have h5 : 1 < S.card := one_lt_card.mpr ⟨a, ha, b, hb, hab⟩
  omega

/-- Every run of neighbor joining extends to a complete run. -/
private lemma njRun_complete {X : Type*} [Fintype X] [DecidableEq X] {d : X → X → ℝ} :
    ∀ n, ∀ {S : Finset (Finset X)} {Dc : Finset X → Finset X → ℝ} {C : Finset (Finset X)},
      S.card = n → NJRun d S Dc C →
      ∃ S' Dc' C', NJRun d S' Dc' C' ∧ S'.card ≤ 3 ∧ C ⊆ C' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S Dc C hn hr
    by_cases h3 : S.card ≤ 3
    · exact ⟨S, Dc, C, hr, h3, subset_rfl⟩
    obtain ⟨a, ha, b, hb, hab, hmin⟩ := exists_min_pair (S := S) (by omega) (qCriterion S Dc)
    obtain ⟨S', Dc', C', h1, h2, h3'⟩ :=
      ih _ (hn ▸ card_join_lt ha hb hab) rfl (NJRun.join hr (by omega) ha hb hab hmin)
    exact ⟨S', Dc', C', h1, h2, (subset_insert _ _).trans h3'⟩

/-- On nearly additive input, with at least four clusters left in a neighbor-joining run,
the union of a pair minimizing the Q-criterion is a side of the true tree (Atteson's theorem
applied to a completion of the run). -/
private lemma njRun_side {X V : Type*} [Fintype X] [DecidableEq X] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ι : X → V} (hT : IsBinaryPhylogeneticTree G ι)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {d : X → X → ℝ}
    (hd : ∀ x y (p : G.Walk (ι x) (ι y)), p.IsPath → d x y = (p.edges.map w).sum)
    {μ : ℝ} (hμ : ∀ a b, G.Adj a b → a ∉ Set.range ι → b ∉ Set.range ι → μ ≤ w s(a, b))
    {D : X → X → ℝ} (hDsymm : ∀ x y, D x y = D y x) (hD0 : ∀ x, D x x = 0)
    (hDd : ∀ x y, x ≠ y → |D x y - d x y| < μ / 2)
    {S : Finset (Finset X)} {Dc : Finset X → Finset X → ℝ} {C : Finset (Finset X)}
    (hr : NJRun D S Dc C) (h4 : 4 ≤ S.card) {a b : Finset X} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b)
    (hmin : ∀ a' ∈ S, ∀ b' ∈ S, a' ≠ b' → qCriterion S Dc a b ≤ qCriterion S Dc a' b') :
    ∃ u v, G.Adj u v ∧ side G ι u v = a ∪ b := by
  obtain ⟨S', Dc', C', hr', h3, hC⟩ := njRun_complete _ rfl (NJRun.join hr h4 ha hb hab hmin)
  obtain ⟨u, v, huv, -, -, hx⟩ := (njRun_splits_of_abs_sub_lt hT hw hd hμ hDsymm hD0 hDd hr' h3
    (a ∪ b)).mp (Or.inl (hC (mem_insert_self _ _)))
  refine ⟨u, v, huv, ?_⟩
  ext x
  rw [hx x]
  classical
  simp [side]

/-- In a run of neighbor joining on nearly additive input, the clusters are sides of the true
tree. -/
private lemma njRun_isPart {X V : Type*} [Fintype X] [DecidableEq X] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ι : X → V} (hT : IsBinaryPhylogeneticTree G ι)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {d : X → X → ℝ}
    (hd : ∀ x y (p : G.Walk (ι x) (ι y)), p.IsPath → d x y = (p.edges.map w).sum)
    {μ : ℝ} (hμ : ∀ a b, G.Adj a b → a ∉ Set.range ι → b ∉ Set.range ι → μ ≤ w s(a, b))
    {D : X → X → ℝ} (hDsymm : ∀ x y, D x y = D y x) (hD0 : ∀ x, D x x = 0)
    (hDd : ∀ x y, x ≠ y → |D x y - d x y| < μ / 2)
    {S : Finset (Finset X)} {Dc : Finset X → Finset X → ℝ} {C : Finset (Finset X)}
    (hr : NJRun D S Dc C) : IsPart G ι S := by
  induction hr with
  | init =>
    refine ⟨fun c hc => ?_, fun c hc c' hc' hne => ?_⟩
    · obtain ⟨x, -, rfl⟩ := mem_image.mp hc
      have hdeg : G.degree (ι x) = 1 := (hT.2.2.1 (ι x)).mpr ⟨x, rfl⟩
      obtain ⟨y, hy, -⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
      exact ⟨ι x, y, hy, side_leaf hT hy⟩
    · obtain ⟨x, -, rfl⟩ := mem_image.mp hc
      obtain ⟨y, -, rfl⟩ := mem_image.mp hc'
      exact disjoint_singleton.mpr fun h => hne (h ▸ rfl)
  | join hr h4 ha hb hab hmin ih =>
    exact isPart_join ih ha hb
      (njRun_side hT hw hd hμ hDsymm hD0 hDd hr h4 ha hb hab hmin)

/-! ### NJMerge runs -/

/-- Every reachable NJMerge state on nearly additive data with agreeing constraints is a
state of unconstrained neighbor joining, and its constraints are restrictions of the true
tree to its clusters. -/
private lemma run_inv {X V : Type*} [Fintype X] [DecidableEq X] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ι : X → V} (hT : IsBinaryPhylogeneticTree G ι)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {d : X → X → ℝ}
    (hd : ∀ x y (p : G.Walk (ι x) (ι y)), p.IsPath → d x y = (p.edges.map w).sum)
    {μ : ℝ} (hμ : ∀ a b, G.Adj a b → a ∉ Set.range ι → b ∉ Set.range ι → μ ≤ w s(a, b))
    {D : X → X → ℝ} (hDsymm : ∀ x y, D x y = D y x) (hD0 : ∀ x, D x x = 0)
    (hDd : ∀ x y, x ≠ y → |D x y - d x y| < μ / 2) {k : ℕ} {T : Fin k → Constraint X}
    (hagrees : ∀ i A, A ∈ (T i).2 ↔ ∃ a b, G.Adj a b ∧
      A = side G ι a b ∩ (T i).1 ∧ A.Nonempty ∧ A ≠ (T i).1)
    {t : State X k} (ht : Run D T t) :
    NJRun D t.clusters t.distance t.formed ∧
      ∀ i, ConsInv G ι t.clusters (T i).1 (t.constraints i) := by
  induction ht with
  | refl => exact ⟨NJRun.init, fun i => consInv_init (hagrees i)⟩
  | @tail s _ _ hstep ih =>
    obtain ⟨hr, hC⟩ := ih
    rcases hstep with ⟨a, b, hcard, ha, hb, hab, -, hmin⟩
    refine ⟨NJRun.join hr hcard ha hb hab ?_, fun i => consInv_relabel (hC i) ha hb⟩
    obtain ⟨a₀, ha₀, b₀, hb₀, hab₀, hmin₀⟩ :=
      exists_min_pair (S := s.clusters) (by omega) (qCriterion s.clusters s.distance)
    have hadm := admissible_of hT (njRun_isPart hT hw hd hμ hDsymm hD0 hDd hr) hC ha₀ hb₀ hab₀
      (njRun_side hT hw hd hμ hDsymm hD0 hDd hr hcard ha₀ hb₀ hab₀ hmin₀)
    intro a' ha' b' hb' hab'
    exact (hmin a₀ ha₀ b₀ hb₀ hab₀ hadm).trans (hmin₀ a' ha' b' hb' hab')

/-- Every reachable NJMerge state on nearly additive data with agreeing constraints
extends to a completed run. -/
private lemma run_progress {X V : Type*} [Fintype X] [DecidableEq X] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ι : X → V} (hT : IsBinaryPhylogeneticTree G ι)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {d : X → X → ℝ}
    (hd : ∀ x y (p : G.Walk (ι x) (ι y)), p.IsPath → d x y = (p.edges.map w).sum)
    {μ : ℝ} (hμ : ∀ a b, G.Adj a b → a ∉ Set.range ι → b ∉ Set.range ι → μ ≤ w s(a, b))
    {D : X → X → ℝ} (hDsymm : ∀ x y, D x y = D y x) (hD0 : ∀ x, D x x = 0)
    (hDd : ∀ x y, x ≠ y → |D x y - d x y| < μ / 2) {k : ℕ} {T : Fin k → Constraint X}
    (hagrees : ∀ i A, A ∈ (T i).2 ↔ ∃ a b, G.Adj a b ∧
      A = side G ι a b ∩ (T i).1 ∧ A.Nonempty ∧ A ≠ (T i).1) :
    ∀ n, ∀ t : State X k, t.clusters.card = n → Run D T t →
      ∃ u, Relation.ReflTransGen Step t u ∧ u.clusters.card ≤ 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t hn ht
    by_cases h3 : t.clusters.card ≤ 3
    · exact ⟨t, .refl, h3⟩
    obtain ⟨hr, hC⟩ := run_inv hT hw hd hμ hDsymm hD0 hDd hagrees ht
    obtain ⟨a₀, ha₀, b₀, hb₀, hab₀, hmin₀⟩ :=
      exists_min_pair (S := t.clusters) (by omega) (qCriterion t.clusters t.distance)
    have hadm := admissible_of hT (njRun_isPart hT hw hd hμ hDsymm hD0 hDd hr) hC ha₀ hb₀ hab₀
      (njRun_side hT hw hd hμ hDsymm hD0 hDd hr (by omega) ha₀ hb₀ hab₀ hmin₀)
    have hstep := Step.join t a₀ b₀ (by omega) ha₀ hb₀ hab₀ hadm
      fun a' ha' b' hb' hab' _ => hmin₀ a' ha' b' hb' hab'
    obtain ⟨u, hu, hu3⟩ :=
      ih _ (hn ▸ card_join_lt ha₀ hb₀ hab₀) _ rfl (Relation.ReflTransGen.tail ht hstep)
    exact ⟨u, Relation.ReflTransGen.head hstep hu, hu3⟩

/-- **NJMerge returns the true tree on nearly additive input** (Molloy–Warnow, Theorem 3).
Let `(G, ι)` be the true unrooted binary tree with positive branch lengths `w`, and let `d`
be its path-length metric. The constraints are binary trees on nonempty, pairwise disjoint
leaf sets covering all taxa, and each agrees with the true tree. Let `D` be a symmetric
zero-diagonal dissimilarity whose error at every pair is strictly less than half the shortest
branch length `μ`; `hμ` and `hmin` specify the minimum over all edges, including pendant edges.
Then every reachable NJMerge prefix has a completed extension, and every completed run
returns exactly the true internal-edge splits. Thus arbitrary choices among tied admissible
pairs cannot lead to failure or an incorrect topology. Binaryness of the true tree is explicit.
Branch-length estimates are not asserted.

Source: E. K. Molloy and T. Warnow, *Statistically consistent divide-and-conquer pipelines for
phylogeny estimation using NJMerge*, Algorithms for Molecular Biology 14 (2019), 14,
Definitions 1–2 and Theorem 3, <https://doi.org/10.1186/s13015-019-0151-x>.
The finite taxon set and the usual symmetric, zero-diagonal dissimilarity convention are
explicit. Agreement uses restriction of the full edge-split system; the conclusion follows
the topology convention of `njRun_splits_of_abs_sub_lt`. -/
public theorem returns_trueTree {X V : Type*} [Fintype X] [DecidableEq X]
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (ι : X → V)
    (hT : IsBinaryPhylogeneticTree G ι) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (d D : X → X → ℝ)
    (hd : ∀ x y (p : G.Walk (ι x) (ι y)), p.IsPath → d x y = (p.edges.map w).sum)
    (μ : ℝ) (hμ : ∀ e ∈ G.edgeSet, μ ≤ w e) (hmin : ∃ e ∈ G.edgeSet, w e = μ)
    (hDsymm : ∀ x y, D x y = D y x) (hD0 : ∀ x, D x x = 0)
    (hDd : ∀ x y, |D x y - d x y| < μ / 2)
    (k : ℕ) (T : Fin k → Constraint X)
    (hconstraints : ∀ i, (T i).1.Nonempty ∧ IsBinaryConstraint (T i))
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (T i).1 (T j).1)
    (hcover : ∀ x, ∃ i, x ∈ (T i).1)
    (hagrees : ∀ i A, A ∈ (T i).2 ↔ ∃ a b, G.Adj a b ∧
      A = side G ι a b ∩ (T i).1 ∧ A.Nonempty ∧ A ≠ (T i).1) :
    ∀ t, Run D T t →
      (∃ u, Relation.ReflTransGen Step t u ∧ u.clusters.card ≤ 3) ∧
      (t.clusters.card ≤ 3 → ∀ A : Finset X,
        (A ∈ t.formed ∨ univ \ A ∈ t.formed) ↔
          ∃ a b, G.Adj a b ∧ a ∉ Set.range ι ∧ b ∉ Set.range ι ∧
            ∀ x, x ∈ A ↔ (G.deleteEdges {s(a, b)}).Reachable (ι x) a)
    := by
  -- The argument only uses agreement of the constraints with the true tree: the attained
  -- minimum, binaryness, disjointness and covering of the constraints are not needed.
  have _ := hmin
  have _ := hconstraints
  have _ := hdisjoint
  have _ := hcover
  have hμ' : ∀ a b, G.Adj a b → a ∉ Set.range ι → b ∉ Set.range ι → μ ≤ w s(a, b) :=
    fun a b hab _ _ => hμ _ (G.mem_edgeSet.mpr hab)
  have hDd' : ∀ x y, x ≠ y → |D x y - d x y| < μ / 2 := fun x y _ => hDd x y
  intro t ht
  exact ⟨run_progress hT hw hd hμ' hDsymm hD0 hDd' hagrees _ t rfl ht, fun h3 A =>
    njRun_splits_of_abs_sub_lt hT hw hd hμ' hDsymm hD0 hDd'
      (run_inv hT hw hd hμ' hDsymm hD0 hDd' hagrees ht).1 h3 A⟩

end WantedExt.Biology.NJMergeWanted
