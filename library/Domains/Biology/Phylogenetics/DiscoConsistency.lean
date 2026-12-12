/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Probability.Independence.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Probability.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# DISCO decomposition and consistency under gene duplication and loss

DISCO (Willson, Roddur, Liu, Zaharias and Warnow, 2022) splits a rooted, tagged multicopy gene
family tree into single-copy trees by detaching, at every duplication vertex, the retained tree with
fewer species; a given tie choice decides when the two numbers of species are equal. This file
proves `ae_eventually_astralDisco_quartets_eq`:

* if the gene copies have distinct identities and a vertex is tagged as a duplication exactly when
  the species below its two children overlap, DISCO partitions the gene copies into single-copy,
  duplication-free trees, each the restriction of the input tree to its leaves;
* any two distinct copies in one output are orthologous;
* under gene duplication and loss alone, with correct rooting and tagging, every cluster of an
  output is a cluster of the species tree restricted to the species of that output, so an output
  displays only quartets of the species tree. Suppose moreover that the events "the `i`-th family is
  a complete single-copy tree with the species tree's quartets" are measurable and independent with
  one common positive probability, and that, once such a family has been sampled, the candidates
  include a species tree with these quartets. Then such a family is almost surely sampled, by the
  second Borel–Cantelli lemma; from then on that candidate attains the largest possible quartet
  score, and any exact ASTRAL maximizer must display all quartets of the species tree, so it has
  exactly these quartets.

The definitions and the statement are those of the wanted statement they replace.
-/

@[expose] public section

namespace WantedExt.Biology.DiscoConsistencyWanted

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

/-- A finite binary tree with labelled leaves; `true` tags a duplication. -/
inductive TaggedTree (α : Type*)
  | leaf (label : α)
  | node (duplication : Bool) (left right : TaggedTree α)
  deriving DecidableEq

/-- The leaf labels of a tree, from left to right, with repetitions. -/
def leaves {α : Type*} : TaggedTree α → List α
  | .leaf a => [a]
  | .node _ l r => leaves l ++ leaves r

/-- The set of leaf labels of a tree. -/
def labels {α : Type*} [DecidableEq α] (t : TaggedTree α) : Finset α :=
  (leaves t).toFinset

/-- Relabel every leaf by `f`, keeping the shape and the tags. -/
def mapLabels {α β : Type*} (f : α → β) : TaggedTree α → TaggedTree β
  | .leaf a => .leaf (f a)
  | .node d l r => .node d (mapLabels f l) (mapLabels f r)

/-- The clusters of a rooted tree: the label sets of the subtrees below its vertices. -/
def clusters {α : Type*} [DecidableEq α] : TaggedTree α → Finset (Finset α)
  | .leaf a => {{a}}
  | .node d l r => insert (labels (.node d l r)) (clusters l ∪ clusters r)

/-- For four leaves present in the tree, an edge separates `a,b` from `c,d`. -/
def DisplaysQuartet {α : Type*} [DecidableEq α] (t : TaggedTree α) (a b c d : α) : Prop :=
  ∃ C ∈ clusters t,
    (a ∈ C ∧ b ∈ C ∧ c ∉ C ∧ d ∉ C) ∨
      (c ∈ C ∧ d ∈ C ∧ a ∉ C ∧ b ∉ C)

instance {α : Type*} [DecidableEq α] (t : TaggedTree α) (a b c d : α) :
    Decidable (DisplaysQuartet t a b c d) := by
  unfold DisplaysQuartet
  infer_instance

/-- Two trees have the same leaves and display the same quartets on every four distinct labels. -/
def SameUnrooted {α : Type*} [DecidableEq α] (t u : TaggedTree α) : Prop :=
  (leaves t).Perm (leaves u) ∧
    ∀ a b c d, [a, b, c, d].Nodup →
      (DisplaysQuartet t a b c d ↔ DisplaysQuartet u a b c d)

/-- A leaf carries a gene-copy identity independently of its species label. -/
abbrev GeneTree (n : ℕ) := TaggedTree (ℕ × Fin n)

/-- The species present in a gene tree. -/
def species {n : ℕ} (g : GeneTree n) : Finset (Fin n) :=
  (labels g).image Prod.snd

/-- Distinct leaves of the gene tree carry distinct copy identities. -/
def WellFormed {n : ℕ} (g : GeneTree n) : Prop :=
  ((leaves g).map Prod.fst).Nodup

/-- No species occurs twice among the leaves of the gene tree. -/
def SingleCopy {n : ℕ} (g : GeneTree n) : Prop :=
  ((leaves g).map Prod.snd).Nodup

/-- No vertex of the tree is tagged as a duplication. -/
def NoDuplications {α : Type*} : TaggedTree α → Prop
  | .leaf _ => True
  | .node d l r => d = false ∧ NoDuplications l ∧ NoDuplications r

/-- A species tree on `Fin n`: every species is a leaf exactly once and no vertex is tagged as a
duplication. -/
def IsSpeciesTree {n : ℕ} (s : TaggedTree (Fin n)) : Prop :=
  (leaves s).Nodup ∧ labels s = Finset.univ ∧ NoDuplications s

/-- ASTRAL-Pro's overlap test on the two descendant species sets. -/
def OverlapTagged {n : ℕ} : GeneTree n → Prop
  | .leaf _ => True
  | .node d l r => OverlapTagged l ∧ OverlapTagged r ∧
      (d = true ↔ ¬ Disjoint (species l) (species r))

/-- Surviving genealogies generated by speciation, duplication, and loss alone.
Loss contracts the edge with no surviving descendant; duplication repeats the same
species lineage. There is no incomplete lineage sorting or transfer constructor. -/
inductive GDLHistory {n : ℕ} : TaggedTree (Fin n) → GeneTree n → Prop
  | leaf (a : Fin n) (copy : ℕ) : GDLHistory (.leaf a) (.leaf (copy, a))
  | speciation (s₁ s₂ : TaggedTree (Fin n)) (g₁ g₂ : GeneTree n) :
      GDLHistory s₁ g₁ → GDLHistory s₂ g₂ →
        GDLHistory (.node false s₁ s₂) (.node false g₁ g₂)
  | duplication (s : TaggedTree (Fin n)) (g₁ g₂ : GeneTree n) :
      GDLHistory s g₁ → GDLHistory s g₂ → GDLHistory s (.node true g₁ g₂)
  | lossLeft (s₁ s₂ : TaggedTree (Fin n)) (g : GeneTree n) :
      GDLHistory s₂ g → GDLHistory (.node false s₁ s₂) g
  | lossRight (s₁ s₂ : TaggedTree (Fin n)) (g : GeneTree n) :
      GDLHistory s₁ g → GDLHistory (.node false s₁ s₂) g

/-- Two distinct surviving copies have a speciation as their last common ancestor. -/
def Orthologous {n : ℕ} : GeneTree n → (ℕ × Fin n) → (ℕ × Fin n) → Prop
  | .leaf _, _, _ => False
  | .node d l r, a, b => Orthologous l a b ∨ Orthologous r a b ∨
      (d = false ∧
        ((a ∈ labels l ∧ b ∈ labels r) ∨ (a ∈ labels r ∧ b ∈ labels l)))

/-- Postorder DISCO on a rooted, tagged gene tree. At a vertex tagged as a duplication it keeps the
retained tree of the child whose retained tree has more distinct species and detaches the other
child's retained tree; `tie g = true` detaches the left one when the distinct-species counts are
equal. At a speciation vertex it joins the two retained trees under a speciation vertex. It returns
the retained tree and every detached clade. -/
def disco {n : ℕ} (tie : GeneTree n → Bool) : GeneTree n → GeneTree n × List (GeneTree n)
  | .leaf a => (.leaf a, [])
  | .node d l r =>
      let (l', ls) := disco tie l
      let (r', rs) := disco tie r
      if d then
        if (species l').card < (species r').card ∨
            ((species l').card = (species r').card ∧ tie (.node d l r) = true) then
          (r', l' :: (ls ++ rs))
        else
          (l', r' :: (ls ++ rs))
      else
        (.node false l' r', ls ++ rs)

/-- All DISCO outputs of a gene tree: the retained tree followed by the detached clades. -/
def outputs {n : ℕ} (tie : GeneTree n → Bool) (g : GeneTree n) : List (GeneTree n) :=
  let result := disco tie g
  result.1 :: result.2

/-- Restrict to selected leaves, suppressing vertices with only one surviving child. -/
def prune {α : Type*} (keep : α → Bool) : TaggedTree α → Option (TaggedTree α)
  | .leaf a => if keep a then some (.leaf a) else none
  | .node d l r =>
      match prune keep l, prune keep r with
      | some l', some r' => some (.node d l' r')
      | some l', none => some l'
      | none, some r' => some r'
      | none, none => none

/-- The DISCO outputs have pairwise disjoint label sets, together list every leaf exactly once,
and each is single-copy, duplication-free and the restriction of the input tree to its labels. -/
def Decomposition {n : ℕ} (tie : GeneTree n → Bool) (g : GeneTree n) : Prop :=
  (outputs tie g).Pairwise (fun t u => Disjoint (labels t) (labels u)) ∧
    ((outputs tie g).flatMap leaves).Perm (leaves g) ∧
    ∀ t ∈ outputs tie g, SingleCopy t ∧ NoDuplications t ∧
      prune (fun a => decide (a ∈ labels t)) g = some t

/-- Any two distinct gene copies in one DISCO output are orthologous in the input tree. -/
def OnlyOrthologs {n : ℕ} (tie : GeneTree n → Bool) (g : GeneTree n) : Prop :=
  ∀ t ∈ outputs tie g, ∀ a ∈ labels t, ∀ b ∈ labels t,
    a ≠ b → Orthologous g a b

/-- The quartets of a species-labelled tree: the four-tuples `(a, b, c, d)` of distinct labels of
the tree such that the tree displays `ab|cd`. -/
def quartets {n : ℕ} (s : TaggedTree (Fin n)) :
    Finset (Fin n × Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun q =>
    q.1 ∈ labels s ∧ q.2.1 ∈ labels s ∧
      q.2.2.1 ∈ labels s ∧ q.2.2.2 ∈ labels s ∧
      [q.1, q.2.1, q.2.2.1, q.2.2.2].Nodup ∧
      DisplaysQuartet s q.1 q.2.1 q.2.2.1 q.2.2.2

/-- A gene tree matches the species tree when it is single-copy, contains every species and has
the species tree's quartets. -/
def MatchesSpecies {n : ℕ} (g : GeneTree n) (s : TaggedTree (Fin n)) : Prop :=
  SingleCopy g ∧ species g = Finset.univ ∧ quartets (mapLabels Prod.snd g) = quartets s

/-- The quartet score of a candidate species tree `s` on the first `N` families: for each family
`g i` with `i < N` and each DISCO output `t` of it, count the quartets (ordered four-tuples of
distinct species) that both `t` and `s` display, and add these counts. Outputs with fewer than
four species contribute zero. -/
def quartetScore {n : ℕ} (tie : GeneTree n → Bool) (g : ℕ → GeneTree n)
    (N : ℕ) (s : TaggedTree (Fin n)) : ℕ :=
  ∑ i ∈ Finset.range N,
    ((outputs tie (g i)).map fun t =>
      (quartets (mapLabels Prod.snd t) ∩ quartets s).card).sum

/-- Exact ASTRAL quartet maximization in its supplied candidate search space. -/
def AstralRun {n : ℕ} (tie : GeneTree n → Bool) (g : ℕ → GeneTree n)
    (N : ℕ) (candidates : Set (TaggedTree (Fin n))) (s : TaggedTree (Fin n)) : Prop :=
  IsSpeciesTree s ∧ s ∈ candidates ∧ ∀ t, IsSpeciesTree t → t ∈ candidates →
    quartetScore tie g N t ≤ quartetScore tie g N s

/-! ## Trees, labels and clusters -/

section Trees

variable {α : Type*}

private theorem leaves_node (d : Bool) (l r : TaggedTree α) :
    leaves (.node d l r) = leaves l ++ leaves r := rfl

private theorem mem_labels [DecidableEq α] {t : TaggedTree α} {a : α} :
    a ∈ labels t ↔ a ∈ leaves t := by
  simp [labels]

private theorem labels_leaf [DecidableEq α] (a : α) : labels (TaggedTree.leaf a) = {a} := by
  simp [labels, leaves]

private theorem labels_node [DecidableEq α] (d : Bool) (l r : TaggedTree α) :
    labels (.node d l r) = labels l ∪ labels r := by
  ext a
  simp [labels, leaves]

private theorem leaves_mapLabels {β : Type*} (f : α → β) (t : TaggedTree α) :
    leaves (mapLabels f t) = (leaves t).map f := by
  induction t with
  | leaf a => rfl
  | node d l r ihl ihr => simp [mapLabels, leaves, ihl, ihr]

private theorem labels_mapLabels [DecidableEq α] {β : Type*} [DecidableEq β] (f : α → β)
    (t : TaggedTree α) : labels (mapLabels f t) = (labels t).image f := by
  ext b
  simp [labels, leaves_mapLabels]

private theorem clusters_subset [DecidableEq α] {t : TaggedTree α} {C : Finset α}
    (h : C ∈ clusters t) : C ⊆ labels t := by
  induction t with
  | leaf a =>
    simp only [clusters, Finset.mem_singleton] at h
    simp [h, labels_leaf]
  | node d l r ihl ihr =>
    simp only [clusters, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · exact h ▸ subset_rfl
    · exact (ihl h).trans (by rw [labels_node]; exact Finset.subset_union_left)
    · exact (ihr h).trans (by rw [labels_node]; exact Finset.subset_union_right)

private theorem labels_mem_clusters [DecidableEq α] (t : TaggedTree α) : labels t ∈ clusters t := by
  cases t with
  | leaf a => simp [clusters, labels_leaf]
  | node d l r => simp [clusters]

private theorem mem_clusters_left [DecidableEq α] {d : Bool} {l r : TaggedTree α} {C : Finset α}
    (h : C ∈ clusters l) : C ∈ clusters (.node d l r) := by
  simp [clusters, h]

private theorem mem_clusters_right [DecidableEq α] {d : Bool} {l r : TaggedTree α} {C : Finset α}
    (h : C ∈ clusters r) : C ∈ clusters (.node d l r) := by
  simp [clusters, h]

private theorem nodup_left {d : Bool} {l r : TaggedTree α} (h : (leaves (.node d l r)).Nodup) :
    (leaves l).Nodup := (List.nodup_append.1 h).1

private theorem nodup_right {d : Bool} {l r : TaggedTree α} (h : (leaves (.node d l r)).Nodup) :
    (leaves r).Nodup := (List.nodup_append.1 h).2.1

private theorem disjoint_labels [DecidableEq α] {d : Bool} {l r : TaggedTree α}
    (h : (leaves (.node d l r)).Nodup) : Disjoint (labels l) (labels r) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  exact (List.nodup_append.1 h).2.2 a (mem_labels.1 ha) a (mem_labels.1 hb) rfl

/-- Two clusters of a tree with distinct leaves are nested or disjoint. -/
private theorem laminar [DecidableEq α] {t : TaggedTree α} (ht : (leaves t).Nodup)
    {C D : Finset α} (hC : C ∈ clusters t) (hD : D ∈ clusters t) :
    C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := by
  induction t with
  | leaf a =>
    simp only [clusters, Finset.mem_singleton] at hC hD
    exact Or.inl (by rw [hC, hD])
  | node d l r ihl ihr =>
    have hlr := disjoint_labels ht
    have hC₀ := clusters_subset hC
    have hD₀ := clusters_subset hD
    simp only [clusters, Finset.mem_insert, Finset.mem_union] at hC hD
    rcases hC with rfl | hC | hC
    · exact Or.inr (Or.inl hD₀)
    · rcases hD with rfl | hD | hD
      · exact Or.inl hC₀
      · exact ihl (nodup_left ht) hC hD
      · exact Or.inr (Or.inr (Finset.disjoint_of_subset_left (clusters_subset hC)
          (Finset.disjoint_of_subset_right (clusters_subset hD) hlr)))
    · rcases hD with rfl | hD | hD
      · exact Or.inl hC₀
      · exact Or.inr (Or.inr (Finset.disjoint_of_subset_left (clusters_subset hC)
          (Finset.disjoint_of_subset_right (clusters_subset hD) hlr.symm)))
      · exact ihr (nodup_right ht) hC hD

/-- Every set of at least two labels has a cluster meeting it in exactly two labels. -/
private theorem exists_cherry [DecidableEq α] (t : TaggedTree α) :
    ∀ X : Finset α, X ⊆ labels t → 2 ≤ X.card → ∃ C ∈ clusters t, (X ∩ C).card = 2 := by
  induction t with
  | leaf a =>
    intro X hX h2
    have : X.card ≤ 1 := (Finset.card_le_card hX).trans (by simp [labels_leaf])
    omega
  | node d l r ihl ihr =>
    intro X hX h2
    by_cases hl : 2 ≤ (X ∩ labels l).card
    · obtain ⟨C, hC, hc⟩ := ihl _ Finset.inter_subset_right hl
      refine ⟨C, mem_clusters_left hC, ?_⟩
      have hCl := clusters_subset hC
      have : X ∩ labels l ∩ C = X ∩ C := by
        ext a
        simp only [Finset.mem_inter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hCl h.2⟩, h.2⟩⟩
      rwa [← this]
    by_cases hr : 2 ≤ (X ∩ labels r).card
    · obtain ⟨C, hC, hc⟩ := ihr _ Finset.inter_subset_right hr
      refine ⟨C, mem_clusters_right hC, ?_⟩
      have hCr := clusters_subset hC
      have : X ∩ labels r ∩ C = X ∩ C := by
        ext a
        simp only [Finset.mem_inter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hCr h.2⟩, h.2⟩⟩
      rwa [← this]
    · refine ⟨labels (.node d l r), labels_mem_clusters _, ?_⟩
      rw [Finset.inter_eq_left.2 hX]
      have hle : X.card ≤ (X ∩ labels l).card + (X ∩ labels r).card := by
        calc X.card = (X ∩ (labels l ∪ labels r)).card := by
              rw [← labels_node d, Finset.inter_eq_left.2 hX]
          _ = ((X ∩ labels l) ∪ (X ∩ labels r)).card := by rw [Finset.inter_union_distrib_left]
          _ ≤ _ := Finset.card_union_le _ _
      omega

/-- Four distinct labels of a tree are separated by an edge in at least one of the three ways. -/
private theorem displays_some [DecidableEq α] {t : TaggedTree α} {a b c d : α}
    (ha : a ∈ labels t) (hb : b ∈ labels t) (hc : c ∈ labels t) (hd : d ∈ labels t)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    DisplaysQuartet t a b c d ∨ DisplaysQuartet t a c b d ∨ DisplaysQuartet t a d b c := by
  have hX : ({a, b, c, d} : Finset α) ⊆ labels t := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have h4 : ({a, b, c, d} : Finset α).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
  obtain ⟨C, hC, hcard⟩ := exists_cherry t _ hX (by omega)
  by_cases ha' : a ∈ C <;> by_cases hb' : b ∈ C <;> by_cases hc' : c ∈ C <;>
    by_cases hd' : d ∈ C <;>
    simp only [Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem,
      Finset.singleton_inter_of_mem, Finset.singleton_inter_of_notMem, ha', hb', hc', hd',
      not_false_eq_true] at hcard <;>
    simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd] at hcard <;>
    first
    | exact Or.inl ⟨C, hC, Or.inl ⟨ha', hb', hc', hd'⟩⟩
    | exact Or.inl ⟨C, hC, Or.inr ⟨hc', hd', ha', hb'⟩⟩
    | exact Or.inr (Or.inl ⟨C, hC, Or.inl ⟨ha', hc', hb', hd'⟩⟩)
    | exact Or.inr (Or.inl ⟨C, hC, Or.inr ⟨hb', hd', ha', hc'⟩⟩)
    | exact Or.inr (Or.inr ⟨C, hC, Or.inl ⟨ha', hd', hb', hc'⟩⟩)
    | exact Or.inr (Or.inr ⟨C, hC, Or.inr ⟨hb', hc', ha', hd'⟩⟩)

private theorem laminar_absurd {C D : Finset α} (h : C ⊆ D ∨ D ⊆ C ∨ Disjoint C D) {x y z : α}
    (hxC : x ∈ C) (hxD : x ∈ D) (hyC : y ∈ C) (hyD : y ∉ D) (hzD : z ∈ D) (hzC : z ∉ C) :
    False := by
  rcases h with h | h | h
  · exact hyD (h hyC)
  · exact hzC (h hzD)
  · exact Finset.disjoint_left.1 h hxC hxD

/-- A tree with distinct leaves cannot display both `ab|cd` and `ac|bd`. -/
private theorem not_displays_both [DecidableEq α] {t : TaggedTree α} (ht : (leaves t).Nodup)
    {a b c d : α} (h₁ : DisplaysQuartet t a b c d) (h₂ : DisplaysQuartet t a c b d) : False := by
  obtain ⟨C, hC, hC'⟩ := h₁
  obtain ⟨D, hD, hD'⟩ := h₂
  have hl := laminar ht hC hD
  rcases hC' with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    rcases hD' with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩
  · exact laminar_absurd hl h1 g1 h2 g3 g2 h3
  · exact laminar_absurd hl h2 g1 h1 g3 g2 h4
  · exact laminar_absurd hl h1 g2 h2 g4 g1 h3
  · exact laminar_absurd hl h2 g2 h1 g4 g1 h4

private theorem displaysQuartet_swap [DecidableEq α] {t : TaggedTree α} {a b c d : α} :
    DisplaysQuartet t a b c d ↔ DisplaysQuartet t a b d c := by
  unfold DisplaysQuartet
  constructor <;> rintro ⟨C, hC, h⟩ <;> exact ⟨C, hC, by tauto⟩

end Trees

/-! ## Quartet sets of species trees -/

section Quartets

variable {n : ℕ}

private theorem mem_quartets {s : TaggedTree (Fin n)} {a b c d : Fin n} :
    (a, b, c, d) ∈ quartets s ↔ a ∈ labels s ∧ b ∈ labels s ∧ c ∈ labels s ∧ d ∈ labels s ∧
      [a, b, c, d].Nodup ∧ DisplaysQuartet s a b c d := by
  simp [quartets]

/-- For two trees with distinct leaves on the same labels, one quartet set inside the other forces
equality. -/
private theorem quartets_eq_of_subset {s s' : TaggedTree (Fin n)} (hs' : (leaves s').Nodup)
    (hl : labels s = labels s') (h : quartets s ⊆ quartets s') : quartets s' = quartets s := by
  refine subset_antisymm ?_ h
  rintro ⟨a, b, c, d⟩ hq
  rw [mem_quartets] at hq ⊢
  obtain ⟨ha, hb, hc, hd, hnd, hdq⟩ := hq
  rw [← hl] at ha hb hc hd
  refine ⟨ha, hb, hc, hd, hnd, ?_⟩
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil, and_true] at hnd'
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hnd'
  rcases displays_some ha hb hc hd hab hac had hbc hbd hcd with h1 | h1 | h1
  · exact h1
  · exfalso
    have hmem : (a, c, b, d) ∈ quartets s := by
      rw [mem_quartets]
      refine ⟨ha, hc, hb, hd, ?_, h1⟩
      simp [hab, hac, had, hbd, hcd, Ne.symm hbc]
    have := (mem_quartets.1 (h hmem)).2.2.2.2.2
    exact not_displays_both hs' hdq this
  · exfalso
    have hmem : (a, d, b, c) ∈ quartets s := by
      rw [mem_quartets]
      refine ⟨ha, hd, hb, hc, ?_, h1⟩
      simp [hab, hac, had, hbc, Ne.symm hbd, Ne.symm hcd]
    have := (mem_quartets.1 (h hmem)).2.2.2.2.2
    exact not_displays_both hs' (displaysQuartet_swap.1 hdq) this

end Quartets

/-! ## The DISCO recursion -/

section Disco

variable {n : ℕ} (tie : GeneTree n → Bool)

private theorem species_eq_labels (t : GeneTree n) : species t = labels (mapLabels Prod.snd t) := by
  rw [labels_mapLabels]
  rfl

private theorem species_node (d : Bool) (l r : GeneTree n) :
    species (.node d l r) = species l ∪ species r := by
  simp [species, labels_node, Finset.image_union]

private theorem disco_node (d : Bool) (l r : GeneTree n) :
    disco tie (.node d l r) =
      if d then
        if (species (disco tie l).1).card < (species (disco tie r).1).card ∨
            ((species (disco tie l).1).card = (species (disco tie r).1).card ∧
              tie (.node d l r) = true) then
          ((disco tie r).1, (disco tie l).1 :: ((disco tie l).2 ++ (disco tie r).2))
        else
          ((disco tie l).1, (disco tie r).1 :: ((disco tie l).2 ++ (disco tie r).2))
      else (.node false (disco tie l).1 (disco tie r).1, (disco tie l).2 ++ (disco tie r).2) :=
  rfl

private theorem mem_outputs_node {d : Bool} {l r t : GeneTree n} :
    t ∈ outputs tie (.node d l r) ↔
      (d = true ∧ (t ∈ outputs tie l ∨ t ∈ outputs tie r)) ∨
        (d = false ∧ (t = .node false (disco tie l).1 (disco tie r).1 ∨ t ∈ (disco tie l).2 ∨
          t ∈ (disco tie r).2)) := by
  cases d <;> simp only [outputs, disco_node] <;> split_ifs <;> simp <;> tauto

private theorem head_mem_outputs (g : GeneTree n) : (disco tie g).1 ∈ outputs tie g := by
  simp [outputs]

private theorem tail_mem_outputs {g t : GeneTree n} (h : t ∈ (disco tie g).2) :
    t ∈ outputs tie g := by
  simp [outputs, h]

/-- The DISCO outputs partition the leaves of the tree. -/
private theorem flatMap_outputs_perm (g : GeneTree n) :
    ((outputs tie g).flatMap leaves).Perm (leaves g) := by
  induction g with
  | leaf a => simp [outputs, disco, leaves]
  | node d l r ihl ihr =>
    simp only [outputs] at ihl ihr
    rw [List.perm_iff_count] at ihl ihr ⊢
    intro x
    have hl := ihl x
    have hr := ihr x
    simp only [List.flatMap_cons, List.count_append] at hl hr
    cases d <;> simp only [outputs, disco_node] <;> split_ifs <;>
      simp only [List.flatMap_cons, List.count_append, List.flatMap_append, leaves_node] <;>
      omega

private theorem leaves_subset_of_mem_outputs {g t : GeneTree n} (ht : t ∈ outputs tie g) :
    ∀ x ∈ leaves t, x ∈ leaves g := by
  intro x hx
  exact (flatMap_outputs_perm tie g).mem_iff.1 (List.mem_flatMap.2 ⟨t, ht, hx⟩)

private theorem labels_subset_of_mem_outputs {g t : GeneTree n} (ht : t ∈ outputs tie g) :
    labels t ⊆ labels g := fun x hx =>
  mem_labels.2 (leaves_subset_of_mem_outputs tie ht x (mem_labels.1 hx))

private theorem species_subset_of_mem_outputs {g t : GeneTree n} (ht : t ∈ outputs tie g) :
    species t ⊆ species g :=
  Finset.image_subset_image (labels_subset_of_mem_outputs tie ht)

/-- With overlap tagging, every DISCO output is single-copy and duplication-free. -/
private theorem singleCopy_outputs {g : GeneTree n} (hg : OverlapTagged g) :
    ∀ t ∈ outputs tie g, SingleCopy t ∧ NoDuplications t := by
  induction g with
  | leaf a =>
    intro t ht
    simp only [outputs, disco, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    simp [SingleCopy, NoDuplications, leaves]
  | node d l r ihl ihr =>
    obtain ⟨hl, hr, hd⟩ := hg
    intro t ht
    rcases (mem_outputs_node tie).1 ht with ⟨-, ht | ht⟩ | ⟨rfl, ht | ht | ht⟩
    · exact ihl hl t ht
    · exact ihr hr t ht
    · subst ht
      have hdis : Disjoint (species l) (species r) := by simpa using hd
      obtain ⟨hl₁, hl₂⟩ := ihl hl _ (head_mem_outputs tie l)
      obtain ⟨hr₁, hr₂⟩ := ihr hr _ (head_mem_outputs tie r)
      refine ⟨?_, rfl, hl₂, hr₂⟩
      rw [SingleCopy, leaves_node, List.map_append, List.nodup_append]
      refine ⟨hl₁, hr₁, ?_⟩
      intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
      have hxl : x.2 ∈ species l := species_subset_of_mem_outputs tie (head_mem_outputs tie l)
        (Finset.mem_image.2 ⟨x, mem_labels.2 hx, rfl⟩)
      have hyr : y.2 ∈ species r := species_subset_of_mem_outputs tie (head_mem_outputs tie r)
        (Finset.mem_image.2 ⟨y, mem_labels.2 hy, rfl⟩)
      exact Finset.disjoint_left.1 hdis hxl (hab ▸ hyr)
    · exact ihl hl t (tail_mem_outputs tie ht)
    · exact ihr hr t (tail_mem_outputs tie ht)

private theorem prune_eq_none {α : Type*} {keep : α → Bool} {t : TaggedTree α}
    (h : ∀ a ∈ leaves t, keep a = false) : prune keep t = none := by
  induction t with
  | leaf a => simp [prune, h a (by simp [leaves])]
  | node d l r ihl ihr =>
    simp [prune, ihl fun a ha => h a (by simp [leaves, ha]),
      ihr fun a ha => h a (by simp [leaves, ha])]

private theorem prune_congr {α : Type*} {keep keep' : α → Bool} {t : TaggedTree α}
    (h : ∀ a ∈ leaves t, keep a = keep' a) : prune keep t = prune keep' t := by
  induction t with
  | leaf a => simp [prune, h a (by simp [leaves])]
  | node d l r ihl ihr =>
    simp only [prune, ihl fun a ha => h a (by simp [leaves, ha]),
      ihr fun a ha => h a (by simp [leaves, ha])]

/-- Pruning a tree with distinct leaves to the labels of a DISCO output recovers that output. -/
private theorem prune_outputs {g : GeneTree n} (hg : (leaves g).Nodup) :
    ∀ t ∈ outputs tie g, prune (fun a => decide (a ∈ labels t)) g = some t := by
  induction g with
  | leaf a =>
    intro t ht
    simp only [outputs, disco, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    simp [prune, labels_leaf]
  | node d l r ihl ihr =>
    have hl := nodup_left hg
    have hr := nodup_right hg
    have hlr := disjoint_labels hg
    have hleft : ∀ t ∈ outputs tie l,
        prune (fun a => decide (a ∈ labels t)) (.node d l r) = some t := by
      intro t ht
      have hnone : prune (fun a => decide (a ∈ labels t)) r = none := by
        refine prune_eq_none fun a ha => ?_
        simp only [decide_eq_false_iff_not]
        intro hat
        exact Finset.disjoint_left.1 hlr (labels_subset_of_mem_outputs tie ht hat)
          (mem_labels.2 ha)
      simp [prune, ihl hl t ht, hnone]
    have hright : ∀ t ∈ outputs tie r,
        prune (fun a => decide (a ∈ labels t)) (.node d l r) = some t := by
      intro t ht
      have hnone : prune (fun a => decide (a ∈ labels t)) l = none := by
        refine prune_eq_none fun a ha => ?_
        simp only [decide_eq_false_iff_not]
        intro hat
        exact Finset.disjoint_left.1 hlr (mem_labels.2 ha)
          (labels_subset_of_mem_outputs tie ht hat)
      simp [prune, ihr hr t ht, hnone]
    intro t ht
    rcases (mem_outputs_node tie).1 ht with ⟨-, ht | ht⟩ | ⟨rfl, ht | ht | ht⟩
    · exact hleft t ht
    · exact hright t ht
    · subst ht
      set l' := (disco tie l).1
      set r' := (disco tie r).1
      have hl' : labels l' ⊆ labels l := labels_subset_of_mem_outputs tie (head_mem_outputs tie l)
      have hr' : labels r' ⊆ labels r := labels_subset_of_mem_outputs tie (head_mem_outputs tie r)
      have h₁ : prune (fun a => decide (a ∈ labels (.node false l' r'))) l =
          prune (fun a => decide (a ∈ labels l')) l := by
        refine prune_congr fun a ha => ?_
        have : a ∉ labels r' := fun h =>
          Finset.disjoint_left.1 hlr (mem_labels.2 ha) (hr' h)
        simp [labels_node, this]
      have h₂ : prune (fun a => decide (a ∈ labels (.node false l' r'))) r =
          prune (fun a => decide (a ∈ labels r')) r := by
        refine prune_congr fun a ha => ?_
        have : a ∉ labels l' := fun h =>
          Finset.disjoint_left.1 hlr (hl' h) (mem_labels.2 ha)
        simp [labels_node, this]
      have e₁ : prune (fun a => decide (a ∈ labels l')) l = some l' :=
        ihl hl _ (head_mem_outputs tie l)
      have e₂ : prune (fun a => decide (a ∈ labels r')) r = some r' :=
        ihr hr _ (head_mem_outputs tie r)
      simp only [prune, h₁, h₂, e₁, e₂]
    · exact hleft t (tail_mem_outputs tie ht)
    · exact hright t (tail_mem_outputs tie ht)

/-- Any two distinct copies in one DISCO output are orthologous in the input tree. -/
private theorem orthologous_of_mem_outputs (g : GeneTree n) :
    ∀ t ∈ outputs tie g, ∀ a ∈ labels t, ∀ b ∈ labels t, a ≠ b → Orthologous g a b := by
  induction g with
  | leaf x =>
    intro t ht a ha b hb hab
    simp only [outputs, disco, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    simp only [labels_leaf, Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  | node d l r ihl ihr =>
    intro t ht a ha b hb hab
    rcases (mem_outputs_node tie).1 ht with ⟨-, ht | ht⟩ | ⟨rfl, ht | ht | ht⟩
    · exact Or.inl (ihl t ht a ha b hb hab)
    · exact Or.inr (Or.inl (ihr t ht a ha b hb hab))
    · subst ht
      have hl' := labels_subset_of_mem_outputs tie (head_mem_outputs tie l)
      have hr' := labels_subset_of_mem_outputs tie (head_mem_outputs tie r)
      rw [labels_node, Finset.mem_union] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact Or.inl (ihl _ (head_mem_outputs tie l) a ha b hb hab)
      · exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨hl' ha, hr' hb⟩⟩)
      · exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨hr' ha, hl' hb⟩⟩)
      · exact Or.inr (Or.inl (ihr _ (head_mem_outputs tie r) a ha b hb hab))
    · exact Or.inl (ihl t (tail_mem_outputs tie ht) a ha b hb hab)
    · exact Or.inr (Or.inl (ihr t (tail_mem_outputs tie ht) a ha b hb hab))

/-- A single-copy tree with overlap tags has no duplication, so DISCO returns it unchanged. -/
private theorem disco_eq_self {g : GeneTree n} (hg : OverlapTagged g) (hsc : SingleCopy g) :
    disco tie g = (g, []) := by
  induction g with
  | leaf a => rfl
  | node d l r ihl ihr =>
    obtain ⟨hl, hr, hd⟩ := hg
    rw [SingleCopy, leaves_node, List.map_append, List.nodup_append] at hsc
    obtain ⟨hl₁, hr₁, hlr⟩ := hsc
    have hdis : Disjoint (species l) (species r) := by
      rw [Finset.disjoint_left]
      intro x hxl hxr
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hxl
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 hxr
      exact hlr _ (List.mem_map.2 ⟨y, mem_labels.1 hy, rfl⟩) _
        (List.mem_map.2 ⟨z, mem_labels.1 hz, rfl⟩) hzy.symm
    have hd' : d = false := by
      cases d
      · rfl
      · exact absurd hdis (hd.1 rfl)
    subst hd'
    rw [disco_node, ihl hl hl₁, ihr hr hr₁]
    rfl

end Disco

/-! ## DISCO outputs of a duplication–loss genealogy agree with the species tree -/

section Agreement

variable {n : ℕ} (tie : GeneTree n → Bool)

/-- Every cluster of the species labelling of `t` is a cluster of `s` restricted to the species
of `t`. -/
private def Agree (s : TaggedTree (Fin n)) (t : GeneTree n) : Prop :=
  ∀ C ∈ clusters (mapLabels Prod.snd t), ∃ D ∈ clusters s, C = D ∩ species t

private theorem Agree.mono {s s' : TaggedTree (Fin n)} {t : GeneTree n} (h : Agree s t)
    (hs : ∀ D ∈ clusters s, D ∈ clusters s') : Agree s' t := by
  intro C hC
  obtain ⟨D, hD, rfl⟩ := h C hC
  exact ⟨D, hs D hD, rfl⟩

private theorem species_subset_of_gdl {s : TaggedTree (Fin n)} {g : GeneTree n}
    (h : GDLHistory s g) : species g ⊆ labels s := by
  induction h with
  | leaf a copy => simp [species, labels_leaf]
  | speciation s₁ s₂ g₁ g₂ _ _ ih₁ ih₂ =>
    rw [species_node, labels_node]
    exact Finset.union_subset_union ih₁ ih₂
  | duplication s g₁ g₂ _ _ ih₁ ih₂ =>
    rw [species_node]
    exact Finset.union_subset ih₁ ih₂
  | lossLeft s₁ s₂ g _ ih => rw [labels_node]; exact ih.trans Finset.subset_union_right
  | lossRight s₁ s₂ g _ ih => rw [labels_node]; exact ih.trans Finset.subset_union_left

private theorem agree_outputs {s : TaggedTree (Fin n)} {g : GeneTree n} (h : GDLHistory s g) :
    (leaves s).Nodup → ∀ t ∈ outputs tie g, Agree s t := by
  induction h with
  | leaf a copy =>
    intro _ t ht
    simp only [outputs, disco, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    intro C hC
    simp only [mapLabels, clusters, Finset.mem_singleton] at hC
    subst hC
    exact ⟨{a}, by simp [clusters], by simp [species, labels_leaf]⟩
  | speciation s₁ s₂ g₁ g₂ h₁ h₂ ih₁ ih₂ =>
    intro hs t ht
    have hs₁ := nodup_left hs
    have hs₂ := nodup_right hs
    have hdis := disjoint_labels hs
    rcases (mem_outputs_node tie).1 ht with ⟨hd, -⟩ | ⟨-, ht | ht | ht⟩
    · exact absurd hd (by simp)
    · subst ht
      set r₁ := (disco tie g₁).1
      set r₂ := (disco tie g₂).1
      have ha₁ : Agree s₁ r₁ := ih₁ hs₁ _ (head_mem_outputs tie g₁)
      have ha₂ : Agree s₂ r₂ := ih₂ hs₂ _ (head_mem_outputs tie g₂)
      have hsp₁ : species r₁ ⊆ labels s₁ :=
        (species_subset_of_mem_outputs tie (head_mem_outputs tie g₁)).trans
          (species_subset_of_gdl h₁)
      have hsp₂ : species r₂ ⊆ labels s₂ :=
        (species_subset_of_mem_outputs tie (head_mem_outputs tie g₂)).trans
          (species_subset_of_gdl h₂)
      intro C hC
      simp only [mapLabels, clusters, Finset.mem_insert, Finset.mem_union] at hC
      rcases hC with rfl | hC | hC
      · refine ⟨labels (.node false s₁ s₂), labels_mem_clusters _, ?_⟩
        have hsub : species (.node false r₁ r₂) ⊆ labels (.node false s₁ s₂) := by
          rw [species_node, labels_node]
          exact Finset.union_subset_union hsp₁ hsp₂
        rw [Finset.inter_eq_right.2 hsub, species_eq_labels]
        rfl
      · obtain ⟨D, hD, rfl⟩ := ha₁ C hC
        refine ⟨D, mem_clusters_left hD, ?_⟩
        have hD₁ := clusters_subset hD
        rw [species_node, Finset.inter_union_distrib_left]
        have : D ∩ species r₂ = ∅ := by
          refine Finset.disjoint_iff_inter_eq_empty.1 ?_
          exact Finset.disjoint_of_subset_left hD₁ (Finset.disjoint_of_subset_right hsp₂ hdis)
        rw [this, Finset.union_empty]
      · obtain ⟨D, hD, rfl⟩ := ha₂ C hC
        refine ⟨D, mem_clusters_right hD, ?_⟩
        have hD₂ := clusters_subset hD
        rw [species_node, Finset.inter_union_distrib_left]
        have : D ∩ species r₁ = ∅ := by
          refine Finset.disjoint_iff_inter_eq_empty.1 ?_
          exact Finset.disjoint_of_subset_left hD₂ (Finset.disjoint_of_subset_right hsp₁ hdis.symm)
        rw [this, Finset.empty_union]
    · exact (ih₁ hs₁ t (tail_mem_outputs tie ht)).mono fun D hD => mem_clusters_left hD
    · exact (ih₂ hs₂ t (tail_mem_outputs tie ht)).mono fun D hD => mem_clusters_right hD
  | duplication s g₁ g₂ _ _ ih₁ ih₂ =>
    intro hs t ht
    rcases (mem_outputs_node tie).1 ht with ⟨-, ht | ht⟩ | ⟨hd, -⟩
    · exact ih₁ hs t ht
    · exact ih₂ hs t ht
    · exact absurd hd (by simp)
  | lossLeft s₁ s₂ g _ ih =>
    intro hs t ht
    exact (ih (nodup_right hs) t ht).mono fun D hD => mem_clusters_right hD
  | lossRight s₁ s₂ g _ ih =>
    intro hs t ht
    exact (ih (nodup_left hs) t ht).mono fun D hD => mem_clusters_left hD

private theorem quartets_subset_of_agree {s : TaggedTree (Fin n)} {t : GeneTree n}
    (h : Agree s t) : quartets (mapLabels Prod.snd t) ⊆ quartets s := by
  obtain ⟨D₀, hD₀, hD₀'⟩ := h _ (labels_mem_clusters _)
  have hsub : labels (mapLabels Prod.snd t) ⊆ labels s := by
    intro x hx
    rw [hD₀'] at hx
    exact clusters_subset hD₀ (Finset.mem_inter.1 hx).1
  rintro ⟨a, b, c, d⟩ hq
  rw [mem_quartets] at hq ⊢
  obtain ⟨ha, hb, hc, hd, hnd, C, hC, hdq⟩ := hq
  refine ⟨hsub ha, hsub hb, hsub hc, hsub hd, hnd, ?_⟩
  obtain ⟨D, hD, rfl⟩ := h C hC
  rw [← species_eq_labels] at ha hb hc hd
  refine ⟨D, hD, ?_⟩
  simp only [Finset.mem_inter] at hdq
  tauto

end Agreement

/-! ## The consistency step -/

section Consistency

variable {n : ℕ}

/-- Let every DISCO output of every family display only quartets of the species tree `s`, and let
one of the first `N` families be its own only output and have all quartets of `s`. If the candidate
set contains a species tree with the quartets of `s`, every exact ASTRAL maximizer on the first `N`
families has the quartets of `s`. -/
private theorem quartets_eq_of_astralRun {s : TaggedTree (Fin n)} (hs : IsSpeciesTree s)
    (tie : GeneTree n → Bool) (G : ℕ → GeneTree n)
    (hG : ∀ i, ∀ t ∈ outputs tie (G i), quartets (mapLabels Prod.snd t) ⊆ quartets s)
    {N i₀ : ℕ} (hi₀N : i₀ < N) (hout : outputs tie (G i₀) = [G i₀])
    (hfull : quartets (mapLabels Prod.snd (G i₀)) = quartets s)
    {cand : Set (TaggedTree (Fin n))}
    (hstar : ∃ t ∈ cand, IsSpeciesTree t ∧ quartets t = quartets s)
    {est : TaggedTree (Fin n)} (hest : AstralRun tie G N cand est) :
    quartets est = quartets s := by
  obtain ⟨t₀, ht₀, ht₀s, hq₀⟩ := hstar
  obtain ⟨hest₁, -, hest₃⟩ := hest
  have hle := hest₃ t₀ ht₀s ht₀
  have hscore : quartetScore tie G N t₀ = quartetScore tie G N s := by
    simp only [quartetScore, hq₀]
  have hsub : quartets s ⊆ quartets est := by
    by_contra hns
    have hlt : quartetScore tie G N est < quartetScore tie G N s := by
      unfold quartetScore
      apply Finset.sum_lt_sum
      · intro i _
        apply List.sum_le_sum
        intro t ht
        rw [Finset.inter_eq_left.2 (hG i t ht)]
        exact Finset.card_le_card Finset.inter_subset_left
      · refine ⟨i₀, Finset.mem_range.2 hi₀N, ?_⟩
        rw [hout]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hfull,
          Finset.inter_self]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, fun heq => hns ?_⟩
        rw [← heq]
        exact Finset.inter_subset_right
    omega
  exact quartets_eq_of_subset hest₁.1 (by rw [hs.2.1, hest₁.2.1]) hsub

end Consistency

/-- **DISCO decomposition and consistency, without the distinct-copies hypothesis.** For any
rooting-and-tagging map `rootTag` that keeps the unrooted topology and tags by descendant-species
overlap, and any tie choices, DISCO partitions the gene copies of a well-formed tree into
single-copy, duplication-free trees, each the restriction of the input tree to its leaves, and any
two distinct copies in one output are orthologous. If moreover every sampled family is almost surely
generated from the species tree `s` by duplication and loss alone and correctly rooted and tagged,
the events that a family is a complete single-copy tree with the quartets of `s` are measurable and
independent with a common positive probability, and the candidate sets contain a species tree with
the quartets of `s` once such a family has been sampled, then almost surely, for all large `N`,
every exact ASTRAL maximizer on the DISCO outputs of the first `N` families has the quartets of `s`.

Source: J. Willson, M. S. Roddur, B. Liu, P. Zaharias, and T. Warnow,
"DISCO: Species Tree Inference using Multicopy Gene Family Tree Decomposition",
Systematic Biology 71 (2022), Algorithm 1 and Theorem 1,
https://doi.org/10.1093/sysbio/syab070. -/
public theorem ae_eventually_astralDisco_quartets_eq_of_gdl
    (n : ℕ) (s : TaggedTree (Fin n)) (hs : IsSpeciesTree s)
    (rootTag : GeneTree n → GeneTree n)
    (hroot : ∀ g, SameUnrooted g (rootTag g))
    (htags : ∀ g, OverlapTagged (rootTag g))
    (tie : GeneTree n → Bool)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (gene history : ℕ → Ω → GeneTree n)
    (hgdl : ∀ i, ∀ᵐ ω ∂P, GDLHistory s (history i ω))
    (hcorrect : ∀ i, ∀ᵐ ω ∂P, rootTag (gene i ω) = history i ω)
    (hmeas : ∀ i, MeasurableSet {ω | MatchesSpecies (gene i ω) s})
    (hident : ∀ i, P {ω | MatchesSpecies (gene i ω) s} =
      P {ω | MatchesSpecies (gene 0 ω) s})
    (hindep : iIndepSet (fun i => {ω | MatchesSpecies (gene i ω) s}) P)
    (hpositive : 0 < P {ω | MatchesSpecies (gene 0 ω) s})
    (candidates : (ℕ → GeneTree n) → ℕ → Set (TaggedTree (Fin n)))
    (hsearch : ∀ g N, (∃ i < N, MatchesSpecies (g i) s) →
      ∃ t ∈ candidates g N, IsSpeciesTree t ∧ quartets t = quartets s) :
    (∀ g, WellFormed g → Decomposition tie (rootTag g)) ∧
      (∀ i, ∀ᵐ ω ∂P, OnlyOrthologs tie (rootTag (gene i ω))) ∧
      (∀ᵐ ω ∂P, ∀ᶠ N in atTop, ∀ estimate,
        AstralRun tie (fun i => rootTag (gene i ω)) N
          (candidates (fun i => gene i ω) N) estimate →
            quartets estimate = quartets s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    have hnd : (leaves (rootTag g)).Nodup := (hroot g).1.nodup_iff.1 (List.Nodup.of_map _ hg)
    have hperm := flatMap_outputs_perm tie (rootTag g)
    have hfl : ((outputs tie (rootTag g)).flatMap leaves).Nodup := hperm.nodup_iff.2 hnd
    refine ⟨?_, hperm, fun t ht => ⟨(singleCopy_outputs tie (htags g) t ht).1,
      (singleCopy_outputs tie (htags g) t ht).2, prune_outputs tie hnd t ht⟩⟩
    refine (List.nodup_flatMap.1 hfl).2.imp fun {t u} htu => ?_
    rw [Finset.disjoint_left]
    intro a hat hau
    exact htu (mem_labels.1 hat) (mem_labels.1 hau)
  · exact fun i => Filter.Eventually.of_forall fun ω => orthologous_of_mem_outputs tie _
  · set M : ℕ → Set Ω := fun i => {ω | MatchesSpecies (gene i ω) s} with hM
    have hsum : ∑' i, P (M i) = ⊤ := by
      rw [tsum_congr hident]
      exact ENNReal.tsum_const_eq_top_of_ne_zero hpositive.ne'
    have hlim : P (limsup M atTop) = 1 := measure_limsup_eq_one hmeas hindep hsum
    have hae₁ : ∀ᵐ ω ∂P, ω ∈ limsup M atTop := by
      rw [ae_iff]
      exact (prob_compl_eq_zero_iff (MeasurableSet.measurableSet_limsup hmeas)).2 hlim
    have hae₂ : ∀ᵐ ω ∂P, ∀ i, rootTag (gene i ω) = history i ω ∧ GDLHistory s (history i ω) :=
      ae_all_iff.2 fun i => (hcorrect i).and (hgdl i)
    filter_upwards [hae₁, hae₂] with ω hω hω₂
    obtain ⟨i₀, hi₀⟩ := (mem_limsup_iff_frequently_mem.1 hω).exists
    have hG : ∀ i, ∀ t ∈ outputs tie (rootTag (gene i ω)),
        quartets (mapLabels Prod.snd t) ⊆ quartets s := by
      intro i t ht
      rw [(hω₂ i).1] at ht
      exact quartets_subset_of_agree (agree_outputs tie (hω₂ i).2 hs.1 t ht)
    have hlab : labels (gene i₀ ω) = labels (rootTag (gene i₀ ω)) := by
      ext a
      simp [mem_labels, (hroot (gene i₀ ω)).1.mem_iff]
    have hsc : SingleCopy (rootTag (gene i₀ ω)) :=
      ((hroot (gene i₀ ω)).1.map Prod.snd).nodup_iff.1 hi₀.1
    have hout : outputs tie (rootTag (gene i₀ ω)) = [rootTag (gene i₀ ω)] := by
      simp [outputs, disco_eq_self tie (htags _) hsc]
    have hfull : quartets (mapLabels Prod.snd (rootTag (gene i₀ ω))) = quartets s := by
      refine (quartets_eq_of_subset (s := mapLabels Prod.snd (rootTag (gene i₀ ω))) hs.1 ?_
        (hG i₀ _ (by rw [hout]; exact List.mem_singleton_self _))).symm
      rw [← species_eq_labels, hs.2.1, species, ← hlab]
      exact hi₀.2.1
    filter_upwards [eventually_gt_atTop i₀] with N hN estimate hest
    exact quartets_eq_of_astralRun hs tie _ hG hN hout hfull
      (hsearch (fun i => gene i ω) N ⟨i₀, hN, hi₀⟩) hest

/-- **DISCO decomposition and consistency.** ASTRAL-Pro chooses a root edge minimizing
its duplication/loss event count and tags descendant-species overlaps. The parameter
`rootTag` supplies rooting and tagging; the hypotheses use topology preservation
(`hroot`), overlap tagging (`htags`), and agreement with the true GDL genealogy
(`hcorrect`), without requiring event-count minimization.

For any tie choices, DISCO partitions the gene copies into single-copy pruned subtrees,
removes all duplications, and, with correct tagging, retains only orthologs. Under
GDL-only discordance, a positive probability of a complete gene tree matching the
unrooted species topology makes exact ASTRAL on these outputs strongly consistent.
The conclusion quantifies over every maximizing tree, including all estimator ties.

Taxa and trees are finite. Independent, identically distributed family sampling is
expressed through the measurable matching events, the only sampling events needed
here. The search-space condition requires a representative of the true topology
once a complete matching family has been observed; unrestricted exact ASTRAL is an
instance. Equality of quartet sets compares unrooted topologies, not rooted child orders.

The hypothesis `hcopies` restates the source's setting of distinct gene copies, and the proof
does not use it.

Source: J. Willson, M. S. Roddur, B. Liu, P. Zaharias, and T. Warnow,
"DISCO: Species Tree Inference using Multicopy Gene Family Tree Decomposition",
Systematic Biology 71 (2022), Algorithm 1 and Theorem 1,
https://doi.org/10.1093/sysbio/syab070. -/
public theorem ae_eventually_astralDisco_quartets_eq
    (n : ℕ) (s : TaggedTree (Fin n)) (hs : IsSpeciesTree s)
    (rootTag : GeneTree n → GeneTree n)
    (hroot : ∀ g, SameUnrooted g (rootTag g))
    (htags : ∀ g, OverlapTagged (rootTag g))
    (tie : GeneTree n → Bool)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (gene history : ℕ → Ω → GeneTree n)
    (hcopies : ∀ i, ∀ᵐ ω ∂P, WellFormed (gene i ω))
    (hgdl : ∀ i, ∀ᵐ ω ∂P, GDLHistory s (history i ω))
    (hcorrect : ∀ i, ∀ᵐ ω ∂P, rootTag (gene i ω) = history i ω)
    (hmeas : ∀ i, MeasurableSet {ω | MatchesSpecies (gene i ω) s})
    (hident : ∀ i, P {ω | MatchesSpecies (gene i ω) s} =
      P {ω | MatchesSpecies (gene 0 ω) s})
    (hindep : iIndepSet (fun i => {ω | MatchesSpecies (gene i ω) s}) P)
    (hpositive : 0 < P {ω | MatchesSpecies (gene 0 ω) s})
    (candidates : (ℕ → GeneTree n) → ℕ → Set (TaggedTree (Fin n)))
    (hsearch : ∀ g N, (∃ i < N, MatchesSpecies (g i) s) →
      ∃ t ∈ candidates g N, IsSpeciesTree t ∧ quartets t = quartets s) :
    (∀ g, WellFormed g → Decomposition tie (rootTag g)) ∧
      (∀ i, ∀ᵐ ω ∂P, OnlyOrthologs tie (rootTag (gene i ω))) ∧
      (∀ᵐ ω ∂P, ∀ᶠ N in atTop, ∀ estimate,
        AstralRun tie (fun i => rootTag (gene i ω)) N
          (candidates (fun i => gene i ω) N) estimate →
            quartets estimate = quartets s) := by
  have _ := hcopies
  exact ae_eventually_astralDisco_quartets_eq_of_gdl n s hs rootTag hroot htags tie P gene history
    hgdl hcorrect hmeas hident hindep hpositive candidates hsearch

end WantedExt.Biology.DiscoConsistencyWanted
