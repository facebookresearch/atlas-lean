/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.RankedGeneTreeRankingsEquivLabeledHistories
public import Mathlib.Data.Fintype.EquivFin

/-!
# Proportional priors on species delimitation and species phylogeny

The proof separates the population partition from the ranking count. The binary hierarchy
product formula computes a ranking count on the collapsed drawing, independently of the
numbering of its leaves. This lets us sum over finite lists of drawings for the small cases,
while using the quotient of drawings for the general probability identities.
-/

@[expose] public section

namespace WantedExt.Biology.ProportionalPriorsWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open scoped Nat

/-- Internal nodes identified by the sets of populations below them. -/
def internalClades {s : ℕ} : PlaneTree (Fin s) → Finset (Finset (Fin s))
  | .leaf _ => ∅
  | .node l r =>
      insert (l.leaves.toFinset ∪ r.leaves.toFinset) (internalClades l ∪ internalClades r)

/-- The retained internal nodes form an ancestor-closed set; the empty set is allowed. -/
def AncestorClosed {s : ℕ} (t : PlaneTree (Fin s))
    (U : Finset (Finset (Fin s))) : Prop :=
  U ⊆ internalClades t ∧
    ∀ C ∈ U, ∀ A ∈ internalClades t, C ⊆ A → A ∈ U

/-- A representation of a joint species-delimitation and species-tree model on `s` populations:
a guide tree together with an ancestor-closed set (`AncestorClosed`) of internal clades of a
chosen drawing of it, the internal nodes kept resolved. It keeps its guide tree even when another
guide tree gives the same model. -/
def Representation (s : ℕ) :=
  {r : RootedBinaryTree (Finset.univ : Finset (Fin s)) × Finset (Finset (Fin s)) //
    AncestorClosed r.1.out.1 r.2}

/-- Restrict the guide to retained nodes, replacing every maximal collapsed subtree by
one leaf labeled by its whole population set. Populations are never split. -/
def collapse {s : ℕ} (U : Finset (Finset (Fin s))) :
    PlaneTree (Fin s) → PlaneTree (Finset (Fin s))
  | .leaf i => .leaf {i}
  | .node l r =>
      if l.leaves.toFinset ∪ r.leaves.toFinset ∈ U then
        .node (collapse U l) (collapse U r)
      else .leaf (l.leaves.toFinset ∪ r.leaves.toFinset)

/-- The species tree with merged population groups as leaves. -/
noncomputable def mergedTree {s : ℕ} (r : Representation s) : PlaneTree (Finset (Fin s)) :=
  collapse r.1.2 r.1.1.out.1

/-- The delimited species, each a set of indivisible populations. -/
noncomputable def speciesGroups {s : ℕ} (r : Representation s) : Finset (Finset (Fin s)) :=
  (mergedTree r).leaves.toFinset

/-- The species count of a representation, defined as the number of its retained internal nodes
plus one. -/
def speciesCount {s : ℕ} (r : Representation s) : ℕ := r.1.2.card + 1

/-- Relabel a grouped topology as a species tree. Zero branch lengths serve only to store
the topology; the priors depend on no branch lengths. -/
def labelSpeciesTree {α : Type*} {n : ℕ} :
    (t : PlaneTree α) → ((a : α) → a ∈ t.leaves → Fin n) → SpeciesTree n
  | .leaf a, f => .leaf (f a (by simp [PlaneTree.leaves]))
  | .node l r, f =>
      .node (labelSpeciesTree l (fun a ha => f a (by simp [PlaneTree.leaves, ha])))
        (labelSpeciesTree r (fun a ha => f a (by simp [PlaneTree.leaves, ha]))) 0

/-- Number the merged groups bijectively for the existing species-tree and history types. -/
noncomputable def speciesTree {s : ℕ} (r : Representation s) :
    SpeciesTree (speciesGroups r).card :=
  labelSpeciesTree (mergedTree r) fun C hC =>
    (speciesGroups r).equivFin ⟨C, by simpa [speciesGroups] using hC⟩

/-- Prior 0 weights a representation by its compatible labeled-history count;
Prior 1 weights every representation by one. -/
noncomputable def weight (prior : Fin 2) {s : ℕ} (r : Representation s) : ℕ :=
  if prior = 0 then
    (Domains.Biology.PopulationGenetics.RankedGeneTree.rankings _ (speciesTree r).clusters).card
  else 1

/-- Replicating each representation by its weight gives the proportional sample space. -/
def PriorSample (prior : Fin 2) (s : ℕ) := Σ r : Representation s, Fin (weight prior r)

/-- The total representation weight. -/
noncomputable def normalizer (prior : Fin 2) (s : ℕ) : ℕ := Nat.card (PriorSample prior s)

/-- The induced probability of exactly `d` species, normalized over representations. -/
noncomputable def speciesProbability (prior : Fin 2) (s d : ℕ) : ℚ :=
  (Nat.card {x : PriorSample prior s // speciesCount x.1 = d} : ℚ) / normalizer prior s

/-- Species-count probabilities in the order `P₁, …, Pₛ`. -/
noncomputable def probabilityVector (prior : Fin 2) (s : ℕ) : List ℚ :=
  (List.range s).map fun i => speciesProbability prior s (i + 1)

open Finset
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.PopulationGenetics.RankedGeneTree

variable {s : ℕ}

private theorem leaves_nonempty {α : Type} [DecidableEq α] (t : PlaneTree α) :
    t.leaves.toFinset.Nonempty := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero t.leaves_ne_zero
  exact ⟨a, Multiset.mem_toFinset.mpr ha⟩

private theorem children_nodup {α : Type} [DecidableEq α] {l r : PlaneTree α}
    (hn : (PlaneTree.node l r).leaves.Nodup) :
    l.leaves.Nodup ∧ r.leaves.Nodup ∧ Disjoint l.leaves.toFinset r.leaves.toFinset := by
  obtain ⟨hl, hr, hd⟩ := Multiset.nodup_add.mp hn
  exact ⟨hl, hr, disjoint_left.mpr fun _ hx hy => Multiset.disjoint_left.mp hd
    (Multiset.mem_toFinset.mp hx) (Multiset.mem_toFinset.mp hy)⟩

private theorem internal_bounds (t : PlaneTree (Fin s)) :
    ∀ C ∈ internalClades t, C.Nonempty ∧ C ⊆ t.leaves.toFinset := by
  induction t with
  | leaf a => simp [internalClades]
  | node l r ihl ihr =>
    intro C hC
    simp only [internalClades, mem_insert, mem_union] at hC
    rw [PlaneTree.leaves, Multiset.toFinset_add]
    rcases hC with rfl | hl | hr
    · exact ⟨(leaves_nonempty l).mono subset_union_left, Subset.rfl⟩
    · exact ⟨(ihl C hl).1, (ihl C hl).2.trans subset_union_left⟩
    · exact ⟨(ihr C hr).1, (ihr C hr).2.trans subset_union_right⟩

-- Families in two disjoint subtrees cannot share a clade, or contain the parent.
private theorem separate {A B : Finset (Fin s)} {L R : Finset (Finset (Fin s))}
    (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B)
    (hl : ∀ C ∈ L, C.Nonempty ∧ C ⊆ A) (hr : ∀ C ∈ R, C.Nonempty ∧ C ⊆ B) :
    Disjoint L R ∧ A ∪ B ∉ L ∪ R := by
  constructor
  · refine disjoint_left.mpr fun C hC hC' => ?_
    obtain ⟨x, hx⟩ := (hl C hC).1
    exact disjoint_left.mp hd ((hl C hC).2 hx) ((hr C hC').2 hx)
  · intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨x, hx⟩ := hb
      exact disjoint_left.mp hd ((hl _ h).2 (mem_union_right _ hx)) hx
    · obtain ⟨x, hx⟩ := ha
      exact disjoint_left.mp hd hx ((hr _ h).2 (mem_union_left _ hx))

private theorem internal_card (t : PlaneTree (Fin s)) (hn : t.leaves.Nodup) :
    (internalClades t).card + 1 = t.leaves.card := by
  induction t with
  | leaf a => simp [internalClades, PlaneTree.leaves]
  | node l r il ir =>
    obtain ⟨hl, hr, hd⟩ := children_nodup hn
    obtain ⟨h, hp⟩ := separate (leaves_nonempty l) (leaves_nonempty r) hd
      (internal_bounds l) (internal_bounds r)
    rw [internalClades, card_insert_of_notMem hp, card_union_of_disjoint h,
      PlaneTree.leaves, Multiset.card_add, ← il hl, ← ir hr]
    omega

private theorem collapse_card (t : PlaneTree (Fin s)) (U : Finset (Finset (Fin s)))
    (hn : t.leaves.Nodup) (hu : ∀ C ∈ U, ∀ A ∈ internalClades t, C ⊆ A → A ∈ U) :
    (collapse U t).leaves.card = (internalClades t ∩ U).card + 1 := by
  induction t with
  | leaf a => simp [collapse, PlaneTree.leaves, internalClades]
  | node l r il ir =>
    obtain ⟨hl, hr, hd⟩ := children_nodup hn
    obtain ⟨h, hp⟩ := separate (leaves_nonempty l) (leaves_nonempty r) hd
      (internal_bounds l) (internal_bounds r)
    rw [collapse]
    split
    next he =>
      have el := il hl fun C hc A ha => hu C hc A (by simp [internalClades, ha])
      have er := ir hr fun C hc A ha => hu C hc A (by simp [internalClades, ha])
      rw [PlaneTree.leaves, Multiset.card_add, el, er, internalClades, insert_inter_of_mem he,
        card_insert_of_notMem (fun h' => hp (mem_inter.mp h').1), union_inter_distrib_right,
        card_union_of_disjoint (h.mono inter_subset_left inter_subset_left)]
      omega
    next he =>
      have hem : internalClades (.node l r) ∩ U = ∅ := by
        refine eq_empty_of_forall_notMem fun C hc => he ?_
        obtain ⟨ha, hb⟩ := mem_inter.mp hc
        apply hu C hb _ (by simp [internalClades])
        simpa [PlaneTree.leaves, Multiset.toFinset_add] using
          (internal_bounds (.node l r) C ha).2
      simp [hem, PlaneTree.leaves]

private theorem group_bounds (U : Finset (Finset (Fin s))) (t : PlaneTree (Fin s)) :
    ∀ C ∈ (collapse U t).leaves, C.Nonempty ∧ C ⊆ t.leaves.toFinset := by
  induction t with
  | leaf a => simp [collapse, PlaneTree.leaves]
  | node l r il ir =>
    rw [collapse, PlaneTree.leaves, Multiset.toFinset_add]
    split
    · intro C hc
      rcases Multiset.mem_add.mp hc with h | h
      · exact ⟨(il C h).1, (il C h).2.trans subset_union_left⟩
      · exact ⟨(ir C h).1, (ir C h).2.trans subset_union_right⟩
    · intro C hc
      rw [PlaneTree.leaves, Multiset.mem_singleton] at hc
      subst C
      exact ⟨(leaves_nonempty l).mono subset_union_left, Subset.rfl⟩

private theorem group_partition (U : Finset (Finset (Fin s))) (t : PlaneTree (Fin s))
    (hn : t.leaves.Nodup) :
    (collapse U t).leaves.Nodup ∧
    (collapse U t).leaves.toFinset.biUnion id = t.leaves.toFinset ∧
    ∀ C ∈ (collapse U t).leaves, ∀ D ∈ (collapse U t).leaves, C ≠ D → Disjoint C D := by
  induction t with
  | leaf a => simp [collapse, PlaneTree.leaves]
  | node l r il ir =>
    obtain ⟨hl, hr, hd⟩ := children_nodup hn
    rw [collapse]
    split
    · obtain ⟨nl, ul, dl⟩ := il hl
      obtain ⟨nr, ur, dr⟩ := ir hr
      have cross : ∀ C ∈ (collapse U l).leaves, ∀ D ∈ (collapse U r).leaves, Disjoint C D :=
        fun C hC D hD => hd.mono (group_bounds U l C hC).2 (group_bounds U r D hD).2
      rw [PlaneTree.leaves, PlaneTree.leaves, Multiset.toFinset_add, Multiset.toFinset_add,
        union_biUnion, ul, ur]
      refine ⟨Multiset.nodup_add.mpr ⟨nl, nr, Multiset.disjoint_left.mpr ?_⟩, rfl, ?_⟩
      · intro C hC hC'
        obtain ⟨x, hx⟩ := (group_bounds U l C hC).1
        exact disjoint_left.mp (cross C hC C hC') hx hx
      · intro C hc D hd' ne
        rcases Multiset.mem_add.mp hc with h | h <;> rcases Multiset.mem_add.mp hd' with k | k
        · exact dl C h D k ne
        · exact cross C h D k
        · exact (cross D k C h).symm
        · exact dr C h D k ne
    · simp [PlaneTree.leaves, Multiset.toFinset_add]

private theorem label_info {α : Type} {n : ℕ} (t : PlaneTree α)
    (f : (a : α) → a ∈ t.leaves → Fin n) :
    (labelSpeciesTree t f).shape.leaves.card = t.leaves.card ∧
    ∀ a (ha : a ∈ t.leaves), f a ha ∈ (labelSpeciesTree t f).shape.leaves := by
  induction t with
  | leaf a =>
    refine ⟨by simp [labelSpeciesTree, SpeciesTree.shape, PlaneTree.leaves], ?_⟩
    intro b hb
    have e : b = a := Multiset.mem_singleton.mp hb
    subst b
    simp [labelSpeciesTree, SpeciesTree.shape, PlaneTree.leaves]
  | node l r il ir =>
    rw [labelSpeciesTree, SpeciesTree.shape, PlaneTree.leaves]
    specialize il (fun a ha => f a (Multiset.mem_add.mpr (Or.inl ha)))
    specialize ir (fun a ha => f a (Multiset.mem_add.mpr (Or.inr ha)))
    refine ⟨by rw [Multiset.card_add, il.1, ir.1, PlaneTree.leaves, Multiset.card_add], ?_⟩
    intro a ha
    rcases Multiset.mem_add.mp ha with h | h
    · exact Multiset.mem_add.mpr (.inl (il.2 a h))
    · exact Multiset.mem_add.mpr (.inr (ir.2 a h))

private theorem groups_info (r : Representation s) :
    (speciesGroups r).card = speciesCount r ∧
    (speciesGroups r).biUnion id = Finset.univ ∧
    (∀ C ∈ speciesGroups r, C.Nonempty) ∧
    (∀ C ∈ speciesGroups r, ∀ D ∈ speciesGroups r, C ≠ D → Disjoint C D) ∧
    (speciesTree r).shape.leaves = (univ : Finset (Fin (speciesGroups r).card)).val := by
  have e := r.1.1.out.2
  have hn := e.symm ▸ (univ : Finset (Fin s)).nodup
  obtain ⟨nd, cov, dis⟩ := group_partition r.1.2 r.1.1.out.1 hn
  have hc : (speciesGroups r).card = (mergedTree r).leaves.card :=
    Multiset.toFinset_card_of_nodup nd
  refine ⟨?_, ?_, fun C h => (group_bounds r.1.2 r.1.1.out.1 C (Multiset.mem_toFinset.mp h)).1,
    fun C h D k => dis C (Multiset.mem_toFinset.mp h) D (Multiset.mem_toFinset.mp k), ?_⟩
  · rw [hc, mergedTree, collapse_card _ _ hn r.2.2, inter_eq_right.mpr r.2.1]
    rfl
  · rw [e, Finset.val_toFinset] at cov
    exact cov
  · let f := fun (C : Finset (Fin s)) (hC : C ∈ (mergedTree r).leaves) =>
      (speciesGroups r).equivFin ⟨C, Multiset.mem_toFinset.mpr hC⟩
    have info := label_info (mergedTree r) f
    refine Eq.symm (Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset univ.nodup).mpr ?_) ?_)
    · intro i _
      obtain ⟨⟨a, ha⟩, rfl⟩ := (speciesGroups r).equivFin.surjective i
      exact info.2 a (Multiset.mem_toFinset.mp ha)
    · change (labelSpeciesTree (mergedTree r) f).shape.leaves.card ≤ _
      rw [info.1, ← hc, ← Finset.card_def, card_univ, Fintype.card_fin]

/-! ## Counting rankings without computing the arbitrary numbering of species -/

-- A binary subtree with k leaves has k - 1 internal nodes.
private def hookProduct {α : Type} : PlaneTree α → ℕ
  | .leaf _ => 1
  | .node l r => (l.leaves.card + r.leaves.card - 1) * hookProduct l * hookProduct r

private theorem hook_label {α : Type} {n : ℕ} (t : PlaneTree α)
    (f : (a : α) → a ∈ t.leaves → Fin n) :
    hookProduct (labelSpeciesTree t f).shape = hookProduct t := by
  induction t with
  | leaf a => rfl
  | node l r il ir =>
    rw [labelSpeciesTree, SpeciesTree.shape, hookProduct, hookProduct,
      (label_info l _).1, (label_info r _).1, il, ir]

private theorem taxa_eq (t : SpeciesTree s) : t.taxa = t.shape.leaves.toFinset := by
  induction t with
  | leaf a => simp [SpeciesTree.taxa, SpeciesTree.shape, PlaneTree.leaves]
  | node l r _ il ir =>
    simp [SpeciesTree.taxa, SpeciesTree.shape, PlaneTree.leaves, Multiset.toFinset_add, il, ir]

private theorem hook_info (t : SpeciesTree s) (hn : t.shape.leaves.Nodup) :
    IsBinaryHierarchy t.taxa t.clusters ∧
    (∏ B ∈ t.clusters.filter (fun B => 1 < B.card), (B.card - 1)) = hookProduct t.shape := by
  induction t with
  | leaf a =>
    refine ⟨isBinaryHierarchy_singleton a, ?_⟩
    simp [SpeciesTree.clusters, SpeciesTree.shape, hookProduct]
  | node l r _ il ir =>
    rw [SpeciesTree.shape] at hn
    obtain ⟨nl, nr, hd⟩ := children_nodup hn
    obtain ⟨hl, pl⟩ := il nl
    obtain ⟨hr, pr⟩ := ir nr
    rw [← taxa_eq, ← taxa_eq] at hd
    have al := (hl.2.1 _ hl.1).1
    have ar := (hr.2.1 _ hr.1).1
    obtain ⟨dis, out⟩ := separate al ar hd hl.2.1 hr.2.1
    have hcard : 1 < (l.taxa ∪ r.taxa).card := by
      rw [card_union_of_disjoint hd]
      have := al.card_pos
      have := ar.card_pos
      omega
    rw [SpeciesTree.clusters, SpeciesTree.taxa, SpeciesTree.shape]
    refine ⟨isBinaryHierarchy_combine hl hr hd rfl, ?_⟩
    rw [filter_insert, ite_eq_left hcard, prod_insert (fun h => out (mem_filter.mp h).1),
      filter_union, prod_union (dis.mono (filter_subset _ _) (filter_subset _ _)), pl, pr,
      hookProduct, card_union_of_disjoint hd, taxa_eq, taxa_eq,
      Multiset.toFinset_card_of_nodup nl, Multiset.toFinset_card_of_nodup nr, mul_assoc]

private def cutWeight (p : Fin 2) (t : PlaneTree (Fin s)) (U : Finset (Finset (Fin s))) :=
  if p = 0 then U.card.factorial / hookProduct (collapse U t) else 1

private theorem weight_info (p : Fin 2) (r : Representation s) :
    weight p r = cutWeight p r.1.1.out.1 r.1.2 ∧ 0 < weight p r := by
  obtain ⟨hc, _, _, _, he⟩ := groups_info r
  obtain ⟨hh, hp⟩ := hook_info (speciesTree r) (by rw [he]; exact univ.nodup)
  rw [taxa_eq, he, Finset.val_toFinset] at hh
  have h := card_rankings_mul hh
  rw [hp] at h
  have e : hookProduct (speciesTree r).shape = hookProduct (mergedTree r) :=
    hook_label _ _
  rw [e] at h
  have fac : ((speciesGroups r).card - 1).factorial = r.1.2.card.factorial := by
    rw [hc, speciesCount, Nat.add_sub_cancel]
  rw [fac] at h
  have pos := Nat.factorial_pos r.1.2.card
  rw [← h] at pos
  unfold weight cutWeight
  split
  · rw [← h, ← show mergedTree r = collapse r.1.2 r.1.1.out.1 from rfl,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero fun e => by simp [e] at pos)]
    exact ⟨rfl, Nat.pos_of_ne_zero fun e => by simp [e] at pos⟩
  · exact ⟨rfl, by decide⟩

/-! ## Counting the fibres of the species count -/

private abbrev Guide (s : ℕ) := RootedBinaryTree (univ : Finset (Fin s))

private theorem guide_card (hs : 0 < s) : Nat.card (Guide s) = (2 * s - 3)‼ := by
  have hu : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, mem_univ _⟩
  simpa using nat_card_rootedBinaryTree _ hu

private theorem guide_info (hs : 0 < s) : Nonempty (Guide s) ∧ Finite (Guide s) := by
  apply Nat.card_pos_iff.mp
  rw [guide_card hs]
  exact Nat.doubleFactorial_pos _

private theorem guide_internal (q : Guide s) : (internalClades q.out.1).card + 1 = s := by
  rw [internal_card _ (by rw [q.out.2]; exact univ.nodup), q.out.2, ← Finset.card_def,
    card_univ, Fintype.card_fin]

private theorem rep_finite (hs : 0 < s) : Finite (Representation s) := by
  let _ := (guide_info hs).2
  unfold Representation
  infer_instance

private theorem sample_finite (p : Fin 2) (hs : 0 < s) : Finite (PriorSample p s) := by
  let _ := rep_finite hs
  unfold PriorSample
  infer_instance

private theorem normalizer_pos (p : Fin 2) (hs : 0 < s) : 0 < normalizer p s := by
  obtain ⟨q⟩ := (guide_info hs).1
  let r : Representation s := ⟨(q, ∅), by simp [AncestorClosed]⟩
  exact Nat.card_pos_iff.mpr ⟨⟨⟨r, 0, (weight_info p r).2⟩⟩, sample_finite p hs⟩

private noncomputable def countAt (p : Fin 2) (s d : ℕ) :=
  Nat.card {x : PriorSample p s // speciesCount x.1 = d}

private theorem count_total (p : Fin 2) (hs : 0 < s) :
    ∑ d ∈ Icc 1 s, countAt p s d = normalizer p s := by
  let _ := sample_finite p hs
  let _ := Fintype.ofFinite (PriorSample p s)
  let g := fun x : PriorSample p s => speciesCount x.1
  have hg : ∀ x, g x ∈ Icc 1 s := by
    intro x
    have h := card_le_card x.1.2.1
    have e := guide_internal x.1.1.1
    simp only [g, speciesCount, mem_Icc]
    omega
  simp only [countAt, normalizer, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [sum_card_fiberwise_eq_card_filter univ (Icc 1 s) g, filter_true_of_mem (fun x _ => hg x),
    card_univ]

private theorem probability_sum (p : Fin 2) (hs : 0 < s) :
    ∑ d ∈ Icc 1 s, speciesProbability p s d = 1 := by
  change (∑ d ∈ Icc 1 s, (countAt p s d : ℚ) / normalizer p s) = 1
  rw [← Finset.sum_div, ← Nat.cast_sum, count_total p hs]
  exact div_self (by exact_mod_cast (normalizer_pos p hs).ne')

private def choices (t : PlaneTree (Fin s)) :=
  (internalClades t).powerset.filter (fun U => ∀ C ∈ U, ∀ A ∈ internalClades t, C ⊆ A → A ∈ U)

private theorem mem_choices (t : PlaneTree (Fin s)) (U : Finset (Finset (Fin s))) :
    U ∈ choices t ↔ AncestorClosed t U := by
  simp only [choices, mem_filter, mem_powerset, AncestorClosed]

private def mass (p : Fin 2) (d : ℕ) (t : PlaneTree (Fin s)) :=
  ∑ U ∈ choices t, if U.card + 1 = d then cutWeight p t U else 0

private theorem count_mass [Fintype (Guide s)] (p : Fin 2) (d : ℕ) :
    countAt p s d = ∑ q : Guide s, mass p d q.out.1 := by
  classical
  let _ : Fintype (Representation s) := by unfold Representation; infer_instance
  let _ : Fintype (PriorSample p s) := by unfold PriorSample; infer_instance
  let f := fun r : Representation s => if speciesCount r = d then weight p r else 0
  have e : countAt p s d = ∑ r : Representation s, f r := by
    rw [countAt, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h := sum_boole (R := ℕ) (fun x : PriorSample p s => speciesCount x.1 = d) univ
    rw [Nat.cast_id] at h
    rw [← h]
    change (∑ x : Σ r : Representation s, Fin (weight p r),
      if speciesCount x.1 = d then (1 : ℕ) else 0) = ∑ r, f r
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro r _
    by_cases he : speciesCount r = d <;> simp [f, he]
  rw [e]
  let pairs := (univ : Finset (Guide s)).sigma fun q => choices q.out.1
  let score := fun x : Σ _ : Guide s, Finset (Finset (Fin s)) =>
    if x.2.card + 1 = d then cutWeight p x.1.out.1 x.2 else 0
  suffices ∑ x ∈ pairs, score x = ∑ r, f r by
    rw [← this, show pairs = univ.sigma (fun q : Guide s => choices q.out.1) from rfl, sum_sigma]
    rfl
  refine sum_bij (fun x h => ⟨(x.1, x.2), (mem_choices _ _).mp (mem_sigma.mp h).2⟩)
    (fun _ _ => mem_univ _) ?_ ?_ ?_
  · rintro ⟨q, U⟩ _ ⟨q', U'⟩ _ he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val he)
    rfl
  · rintro ⟨⟨q, U⟩, hu⟩ _
    exact ⟨⟨q, U⟩, mem_sigma.mpr ⟨mem_univ _, (mem_choices _ _).mpr hu⟩, rfl⟩
  · intro x h
    exact congrArg (fun w => if x.2.card + 1 = d then w else 0)
      (weight_info p ⟨(x.1, x.2), (mem_choices _ _).mp (mem_sigma.mp h).2⟩).1.symm

private theorem extremes (q : Guide s) (hs : 3 ≤ s) :
    mass 1 1 q.out.1 = 1 ∧ mass 1 2 q.out.1 = 1 ∧ mass 1 s q.out.1 = 1 := by
  let t := q.out.1
  let root := t.leaves.toFinset
  have ht : (internalClades t).card + 1 = s := guide_internal q
  have hr : root ∈ internalClades t := by
    suffices ∀ u : PlaneTree (Fin s), 0 < (internalClades u).card →
        u.leaves.toFinset ∈ internalClades u from this t (by omega)
    intro u hn
    cases u with
    | leaf a => simp [internalClades] at hn
    | node l r => simp [internalClades, PlaneTree.leaves, Multiset.toFinset_add]
  have unique (U : Finset (Finset (Fin s))) (hu : AncestorClosed t U)
      (he : ∀ V, AncestorClosed t V → V.card = U.card → V = U) : mass 1 (U.card + 1) t = 1 := by
    unfold mass
    rw [sum_eq_single_of_mem U ((mem_choices _ _).mpr hu)]
    · simp [cutWeight]
    · intro V hv ne
      have : V.card ≠ U.card := fun e => ne (he V ((mem_choices _ _).mp hv) e)
      simp [this]
  refine ⟨unique ∅ (by simp [AncestorClosed]) (fun V _ h => card_eq_zero.mp h), ?_, ?_⟩
  · have hroot : AncestorClosed t {root} := by
      refine ⟨singleton_subset_iff.mpr hr, ?_⟩
      intro C hc A ha hca
      obtain rfl := mem_singleton.mp hc
      exact mem_singleton.mpr (Subset.antisymm (internal_bounds t A ha).2 hca)
    refine unique {root} hroot ?_
    intro V hv hV
    obtain ⟨C, rfl⟩ := card_eq_one.mp (by simpa using hV : V.card = 1)
    have h := hv.2 C (mem_singleton_self _) root hr
      (internal_bounds t C (hv.1 (mem_singleton_self _))).2
    rw [mem_singleton] at h
    rw [h]
  · refine (congrArg (fun d => mass 1 d t) ht.symm).trans ?_
    exact unique (internalClades t) ⟨Subset.rfl, fun _ _ _ ha _ => ha⟩
      (fun _ hv e => eq_of_subset_of_card_le hv.1 e.ge)

private theorem endpoint_probs (hs : 3 ≤ s) :
    speciesProbability 1 s 1 = speciesProbability 1 s 2 ∧
    speciesProbability 1 s 2 = speciesProbability 1 s s := by
  let _ := (guide_info (s := s) (by omega)).2
  let _ := Fintype.ofFinite (Guide s)
  have first : countAt 1 s 1 = countAt 1 s 2 := by
    rw [count_mass, count_mass]
    exact sum_congr rfl fun q _ => (extremes q hs).1.trans (extremes q hs).2.1.symm
  have last : countAt 1 s 2 = countAt 1 s s := by
    rw [count_mass, count_mass]
    exact sum_congr rfl fun q _ => (extremes q hs).2.1.trans (extremes q hs).2.2.symm
  unfold countAt at first last
  simp only [speciesProbability, first, last, and_self]

/-! ## Finite certificates for three, four and five populations -/

-- The chosen representative of a guide need not be the drawing used to enumerate it.
private theorem swap_info {t v : PlaneTree (Fin s)} (h : PlaneTree.Swap t v)
    (U : Finset (Finset (Fin s))) :
    internalClades t = internalClades v ∧
    (collapse U t).leaves = (collapse U v).leaves ∧
    hookProduct (collapse U t) = hookProduct (collapse U v) := by
  induction h with
  | root l r =>
    simp only [internalClades, collapse, union_comm l.leaves.toFinset r.leaves.toFinset,
      union_comm (internalClades l) (internalClades r), true_and]
    split
    · rw [PlaneTree.leaves, PlaneTree.leaves, hookProduct, hookProduct, add_comm,
        Nat.add_comm (collapse U l).leaves.card, mul_right_comm]
      exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  | left r h ih =>
    simp only [internalClades, collapse, swap_leaves h, ih.1, true_and]
    split <;> simp [PlaneTree.leaves, hookProduct, ih.2.1, ih.2.2]
  | right l h ih =>
    simp only [internalClades, collapse, swap_leaves h, ih.1, true_and]
    split <;> simp [PlaneTree.leaves, hookProduct, ih.2.1, ih.2.2]

private theorem drawing_info {t v : PlaneTree (Fin s)} (h : Relation.EqvGen PlaneTree.Swap t v)
    (p : Fin 2) (d : ℕ) : internalClades t = internalClades v ∧ mass p d t = mass p d v := by
  induction h with
  | rel t v h =>
    have hc := (swap_info h ∅).1
    refine ⟨hc, ?_⟩
    unfold mass choices
    rw [hc]
    apply sum_congr rfl
    intro U _
    simp only [cutWeight, (swap_info h U).2.2]
  | refl => exact ⟨rfl, rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih ik => exact ⟨ih.1.trans ik.1, ih.2.trans ik.2⟩

-- Insert the next leaf above the root or recursively at a site in either child.
private def graftAtSites (a : Fin s) : PlaneTree (Fin s) → List (PlaneTree (Fin s))
  | .leaf b => [.node (.leaf a) (.leaf b)]
  | .node l r => .node (.leaf a) (.node l r) ::
      ((graftAtSites a l).map (fun t => .node t r) ++ (graftAtSites a r).map (.node l))

private def guideDrawings (s : ℕ) : List (PlaneTree (Fin s)) :=
  match List.finRange s with
  | [] => []
  | x :: xs => xs.foldl (fun ts a => ts.flatMap (graftAtSites a)) [.leaf x]

-- Distinct clade sets separate these drawings in the quotient. Schröder's count
-- then certifies completeness, without a general correctness proof for the generator.
private def Covers (s : ℕ) :=
  (∀ t ∈ guideDrawings s, t.leaves = (univ : Finset (Fin s)).val) ∧
  ((guideDrawings s).map internalClades).Nodup ∧ (guideDrawings s).length = (2 * s - 3)‼

private theorem count_drawings (hs : 0 < s) (hc : Covers s) (p : Fin 2) (d : ℕ) :
    countAt p s d = ((guideDrawings s).map (mass p d)).sum := by
  classical
  let _ := (guide_info hs).2
  let _ := Fintype.ofFinite (Guide s)
  let ts := guideDrawings s
  let mk : {t // t ∈ ts} → Guide s := fun t => Quotient.mk _ ⟨t.1, hc.1 _ t.2⟩
  let qs := ts.attach.map mk
  have hi (t : {t // t ∈ ts}) : internalClades (mk t).out.1 = internalClades t.1 ∧
      mass p d (mk t).out.1 = mass p d t.1 := by
    apply drawing_info _ p d
    exact Quotient.exact (Quotient.out_eq (mk t))
  have hn : qs.Nodup := by
    apply List.Nodup.of_map (fun q : Guide s => internalClades q.out.1)
    rw [show qs = ts.attach.map mk from rfl, List.map_map]
    have e : (fun q : Guide s => internalClades q.out.1) ∘ mk =
        fun t => internalClades t.1 := funext fun t => (hi t).1
    rw [e, List.attach_map_val]
    exact hc.2.1
  have hu : qs.toFinset = univ := by
    apply (card_eq_iff_eq_univ _).mp
    rw [List.toFinset_card_of_nodup hn, ← Nat.card_eq_fintype_card, guide_card hs]
    simpa [qs, ts] using hc.2.2
  rw [count_mass, ← hu, List.sum_toFinset _ hn]
  unfold qs
  rw [List.map_map]
  have e : (fun q : Guide s => mass p d q.out.1) ∘ mk =
      fun t => mass p d t.1 := funext fun t => (hi t).2
  rw [e, List.attach_map_val]

private def table (p : Fin 2) (s : ℕ) :=
  (List.range s).map fun i => ((guideDrawings s).map (mass p (i + 1))).sum

private def normalize (ns : List ℕ) : List ℚ := ns.map fun n : ℕ => (n : ℚ) / ns.sum

private theorem vector_table (hs : 0 < s) (hc : Covers s) (p : Fin 2) :
    probabilityVector p s = normalize (table p s) := by
  have ht : table p s = (List.range s).map (fun i => countAt p s (i + 1)) := by
    unfold table
    exact List.map_congr_left fun i _ => (count_drawings hs hc p _).symm
  have hsum : (table p s).sum = normalizer p s := by
    rw [ht, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, ← count_total p hs]
    have hi : Icc 1 s = Ico 1 (s + 1) := by ext i; simp only [mem_Icc, mem_Ico]; omega
    rw [hi, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact sum_congr rfl fun i _ => congrArg (countAt p s) (Nat.add_comm i 1)
  unfold normalize
  rw [hsum, ht, List.map_map]
  rfl

-- The kernel checks the clade certificates and the unnormalised integer tables.
private theorem covers_three : Covers 3 := by unfold Covers; decide +kernel
private theorem covers_four : Covers 4 := by unfold Covers; decide +kernel
private theorem covers_five : Covers 5 := by unfold Covers; decide +kernel

private theorem masses_three : table 0 3 = [3, 3, 3] ∧ table 1 3 = [3, 3, 3] := by
  decide +kernel

private theorem masses_four : table 0 4 = [15, 15, 18, 18] ∧ table 1 4 = [15, 15, 18, 15] := by
  decide +kernel

private theorem masses_five_ranked : table 0 5 = [105, 105, 135, 180, 180] := by
  decide +kernel

private theorem masses_five_uniform : table 1 5 = [105, 105, 135, 150, 105] := by
  decide +kernel

/-- **Yang–Rannala proportional priors.** For `s ≥ 3` indivisible labeled populations,
representations are unordered rooted binary guide trees together with an ancestor-closed set `U`
of retained internal nodes. Collapsing the other nodes partitions the populations into `|U| + 1`
nonempty, pairwise disjoint species and gives a binary species tree on those groups, each group
labelling exactly one leaf. Prior 0 weights each representation by the number of compatible
labeled histories of that species tree; Prior 1 weights it by one. The representations and both
weighted sample spaces are finite, each total weight is positive, and the probabilities
`P₁, …, Pₛ` of `1, …, s` species sum to one. For `s = 3` both priors give `(1/3, 1/3, 1/3)`;
for `s = 4`, Prior 0 gives `(5/22, 5/22, 6/22, 6/22)` and Prior 1 `(5/21, 5/21, 6/21, 5/21)`;
for `s = 5`, Prior 0 gives `(7/47, 7/47, 9/47, 12/47, 12/47)` and Prior 1
`(7/40, 7/40, 9/40, 10/40, 7/40)`. Under Prior 1, `P₁ = P₂ = Pₛ` for every `s ≥ 3`.

Source: Z. Yang and B. Rannala, "Unguided species delimitation using DNA sequence data from
multiple loci", Molecular Biology and Evolution 31 (2014), 3125–3135, section "Priors on
Species Delimitation and Species Phylogeny", Table 1 and Discussion,
https://doi.org/10.1093/molbev/msu279 (PMCID PMC4245825). -/
public theorem speciesCount_prior_probabilities :
    (∀ (s : ℕ), 3 ≤ s → ∀ r : Representation s,
      (speciesGroups r).card = speciesCount r ∧
      (speciesGroups r).biUnion id = Finset.univ ∧
      (∀ C ∈ speciesGroups r, C.Nonempty) ∧
      (∀ C ∈ speciesGroups r, ∀ D ∈ speciesGroups r, C ≠ D → Disjoint C D) ∧
      (speciesTree r).shape.leaves =
        (Finset.univ : Finset (Fin (speciesGroups r).card)).val) ∧
    (∀ (s : ℕ), 3 ≤ s →
      Finite (Representation s) ∧
      (∀ prior : Fin 2, Finite (PriorSample prior s) ∧ 0 < normalizer prior s ∧
        (∑ d ∈ Finset.Icc 1 s, speciesProbability prior s d) = 1) ∧
      speciesProbability 1 s 1 = speciesProbability 1 s 2 ∧
      speciesProbability 1 s 2 = speciesProbability 1 s s) ∧
    probabilityVector 0 3 = [1 / 3, 1 / 3, 1 / 3] ∧
    probabilityVector 1 3 = [1 / 3, 1 / 3, 1 / 3] ∧
    probabilityVector 0 4 = [5 / 22, 5 / 22, 6 / 22, 6 / 22] ∧
    probabilityVector 1 4 = [5 / 21, 5 / 21, 6 / 21, 5 / 21] ∧
    probabilityVector 0 5 = [7 / 47, 7 / 47, 9 / 47, 12 / 47, 12 / 47] ∧
    probabilityVector 1 5 = [7 / 40, 7 / 40, 9 / 40, 10 / 40, 7 / 40] := by
  refine ⟨fun _ _ r => groups_info r, ?_, ?_⟩
  · intro s hs
    have h : 0 < s := by omega
    exact ⟨rep_finite h, fun p => ⟨sample_finite p h, normalizer_pos p h, probability_sum p h⟩,
      endpoint_probs hs⟩
  · rw [vector_table (by decide) covers_three 0, vector_table (by decide) covers_three 1,
      vector_table (by decide) covers_four 0, vector_table (by decide) covers_four 1,
      vector_table (by decide) covers_five 0, vector_table (by decide) covers_five 1,
      masses_three.1, masses_three.2, masses_four.1, masses_four.2, masses_five_ranked,
      masses_five_uniform]
    decide +kernel

end WantedExt.Biology.ProportionalPriorsWanted
