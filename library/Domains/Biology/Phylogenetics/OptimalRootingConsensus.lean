/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.ConsensusMonotonicity
public import Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sigma
import Domains.Biology.ComputationalBiology.TBRKernelHier
import Domains.Biology.ComputationalBiology.TBRKernelPorts
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max

/-!
# Strict consensus under alternative rootings of one gene tree

A leaf `a` fixes the naming of edges, not the location of the root. Name each edge by
its side not containing `a`. An internal cluster retained below the consensus root rules
out its two child edges as root placements. Conversely, if the clusters we want to keep
are closed under descent, avoiding their child edges suffices.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.OptimalRootingConsensus

open Finset MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories
  (children internalNodes mem_children mem_internalNodes)
open WantedExt.Biology.TBRKernelWanted.Kernel (IsParentC exists_parentC children_eq card_clusters)
open ConsensusMonotonicity (Hierarchy strictConsensus mem_strictConsensus)

variable {X : Type} [Fintype X] [DecidableEq X] {T : UnrootedBinaryTree X} {a : X}
  {C D E P : Finset X} {H A : Finset (Finset X)}

private def nameEdge (a : X) (C : Finset X) : Finset X := if a ∈ C then Cᶜ else C

private noncomputable def excluded (a : X) (H A : Finset (Finset X)) : Finset (Finset X) :=
  (A.biUnion (children H)).image (nameEdge a)

private def belowRoot (H : Finset (Finset X)) : Finset (Finset X) :=
  (internalNodes H).erase univ

private lemma mem_belowRoot : C ∈ belowRoot H ↔ C ≠ univ ∧ C ∈ H ∧ 1 < C.card := by
  rw [belowRoot, mem_erase, mem_internalNodes]

-- A split cutting C has one side strictly below C, since the tree splits are compatible.
private lemma side_inside (hc : C ∈ edgeSplits T) (hd : D ∈ clusterSet T a)
    (h₁ : ¬ C ⊆ D) (h₂ : ¬ C ⊆ Dᶜ) :
    ∃ E ∈ edgeSplits T, E ⊂ C ∧ nameEdge a E = D := by
  have hs := mem_edgeSplits_of_mem_clusterSet hd
  have ha := notMem_of_mem_clusterSet T a hd
  rcases compatible_of_mem_edgeSplits hs hc with h | h | h | h
  · exact (h₂ (subset_compl_iff_disjoint_left.mpr h)).elim
  · exact ⟨D, hs, ⟨disjoint_compl_right_iff.mp h, h₁⟩, by simp [nameEdge, ha]⟩
  · exact (h₁ (disjoint_compl_left_iff.mp h)).elim
  · exact ⟨Dᶜ, compl_mem_edgeSplits hs, ⟨disjoint_compl_right_iff.mp h, h₂⟩,
      by simp [nameEdge, ha]⟩

-- Relate the two existing descriptions of adjacency in a cluster hierarchy.
private lemma child_iff (hh : IsBinaryHierarchy univ H) (hp : P ∈ H) :
    E ∈ children H P ↔ E ∈ H ∧ IsParentC H E P := by
  rw [mem_children]
  constructor
  · rintro ⟨he, hep, hm⟩
    obtain ⟨Q, hq⟩ := exists_parentC hh he (fun e => hep.not_subset (e ▸ subset_univ P))
    have hqp := hq.2.2 P hp hep
    have eq : Q = P := by
      by_contra hne
      exact hq.2.1.ne (hm Q hq.1 (Finset.ssubset_iff_subset_ne.mpr ⟨hqp, hne⟩)
        hq.2.1.subset).symm
    exact ⟨he, eq ▸ hq⟩
  · rintro ⟨he, h⟩
    refine ⟨he, h.2.1, fun D hd hdp hed => ?_⟩
    by_contra hne
    exact hdp.not_subset (h.2.2 D hd (Finset.ssubset_iff_subset_ne.mpr ⟨hed, Ne.symm hne⟩))

private lemma binary_children (hh : IsBinaryHierarchy univ H) (hc : C ∈ internalNodes H) :
    (children H C).card = 2 := by
  classical
  obtain ⟨hcH, hsize⟩ := mem_internalNodes.mp hc
  obtain ⟨D, hd, E, he, hde, hu⟩ := hh.2.2.2.2 C hcH hsize
  have heq : children H C = H.filter (fun F => IsParentC H F C) := by
    ext F
    rw [child_iff hh hcH, mem_filter]
  rw [heq, children_eq hh hcH hd he hde hu]
  apply card_pair
  rintro rfl
  obtain ⟨x, hx⟩ := (hh.2.1 D hd).1
  exact disjoint_left.mp hde hx hx

private lemma survives (hh : IsBinaryHierarchy univ H)
    (hs : ∀ P ∈ belowRoot H, P ∈ edgeSplits T)
    (hbelow : ∀ E ∈ edgeSplits T, E ⊆ C → E ∈ H)
    (ha : A ⊆ belowRoot H) (hdown : ∀ P ∈ belowRoot H, P ⊆ C → P ∈ A)
    (hc : C ∈ A) (hd : D ∈ clusterSet T a) (hn : D ∉ excluded a H A) : C ⊆ D ∨ C ⊆ Dᶜ := by
  by_contra! h
  obtain ⟨E, he, hec, heq⟩ := side_inside (hs C (ha hc)) hd h.1 h.2
  obtain ⟨hc₀, hcH, -⟩ := mem_belowRoot.mp (ha hc)
  have heH := hbelow E he hec.subset
  obtain ⟨P, hpar⟩ := exists_parentC hh heH (fun e => hec.not_subset (e ▸ subset_univ C))
  have hp := hpar.1
  have hpc := hpar.2.2 C hcH hec
  have hep := (child_iff hh hp).mpr ⟨heH, hpar⟩
  have hP : P ∈ belowRoot H := by
    have hne : P ≠ univ := fun h => hc₀ (Subset.antisymm (subset_univ C) (h ▸ hpc))
    exact mem_belowRoot.mpr ⟨hne, hp, lt_of_le_of_lt (hh.2.1 E heH).1.card_pos
      (card_lt_card (mem_children.mp hep).2.1)⟩
  exact hn (mem_image.mpr ⟨E, mem_biUnion.mpr ⟨P, hdown P hP hpc, hep⟩, heq⟩)

private lemma side_nonempty (a : X) (hc : C ∈ edgeSplits T) : C.Nonempty := by
  by_contra hn
  have ha : a ∉ C := fun h => hn ⟨a, h⟩
  have h : C ∈ clusterSet T a := by rw [clusterSet_eq_filter]; exact mem_filter.mpr ⟨hc, ha⟩
  exact hn ((isBinaryHierarchy_clusterSet T a).2.1 C h).1

-- View each half of the cut edge from any leaf on the other side.
private lemma side_tree (a : X) (hc : C ∈ edgeSplits T) :
    IsBinaryHierarchy C ((edgeSplits T).filter (· ⊆ C)) := by
  obtain ⟨x, hx⟩ := side_nonempty a (compl_mem_edgeSplits hc)
  have hn := mem_compl.mp hx
  have h : C ∈ clusterSet T x := by rw [clusterSet_eq_filter]; exact mem_filter.mpr ⟨hc, hn⟩
  have ht := isBinaryHierarchy_filter (isBinaryHierarchy_clusterSet T x) h
  rw [clusterSet_eq_filter, filter_filter] at ht
  have he : ((edgeSplits T).filter (fun D => x ∉ D ∧ D ⊆ C)) =
      (edgeSplits T).filter (· ⊆ C) :=
    filter_congr fun _ _ => ⟨And.right, fun h => ⟨fun hx' => hn (h hx'), h⟩⟩
  rwa [he] at ht

private lemma binary_root (hd : D ∈ clusterSet T a) :
    IsBinaryHierarchy univ (insert univ (((edgeSplits T).filter (· ⊆ D)) ∪
      ((edgeSplits T).filter (· ⊆ Dᶜ)))) := by
  have h := mem_edgeSplits_of_mem_clusterSet hd
  exact isBinaryHierarchy_combine (side_tree a h) (side_tree a (compl_mem_edgeSplits h))
    (disjoint_compl_right_iff.mpr le_rfl) (Finset.union_compl D)

/-- The binary tree obtained by rooting `T` on the edge with side `D` away from leaf `a`.
Its clusters are the whole leaf set and all the edge sides within either half of that edge.

Source: S. Kundu, M. S. Bansal, "On the impact of uncertain gene tree rooting on
duplication-transfer-loss reconciliation", BMC Bioinformatics 19(Suppl 9):290 (2018),
Definitions 1-5, Lemmas 1 and 2, <https://doi.org/10.1186/s12859-018-2269-0>, PMCID PMC6101088.
(not read; unverified) -/
noncomputable def rooting (T : UnrootedBinaryTree X) (a : X) (D : Finset X)
    (hd : D ∈ clusterSet T a) : Hierarchy X :=
  ⟨insert univ (((edgeSplits T).filter (· ⊆ D)) ∪ ((edgeSplits T).filter (· ⊆ Dᶜ))),
    by exact IsBinaryHierarchy.isHierarchy (binary_root hd)⟩

private lemma mem_rooting (hd : D ∈ clusterSet T a) :
    C ∈ (rooting T a D hd).1 ↔ C = univ ∨ C ∈ edgeSplits T ∧ (C ⊆ D ∨ C ⊆ Dᶜ) := by
  simp only [rooting, mem_insert, mem_union, mem_filter, and_or_left]

variable {R : Finset (Finset X)}

/-- Strict consensus of the rootings at a nonempty collection `R` of edge positions.
Each edge is represented once by the side that excludes the reference leaf `a`.

Source: S. Kundu, M. S. Bansal, "On the impact of uncertain gene tree rooting on
duplication-transfer-loss reconciliation", BMC Bioinformatics 19(Suppl 9):290 (2018),
Definitions 1-5, Lemmas 1 and 2, <https://doi.org/10.1186/s12859-018-2269-0>, PMCID PMC6101088.
(not read; unverified) -/
noncomputable def consensus (T : UnrootedBinaryTree X) (a : X) (R : Finset (Finset X))
    (hr : R ⊆ clusterSet T a) (hne : R.Nonempty) : Hierarchy X := by
  letI : Nonempty ↥R := nonempty_coe_sort.mpr hne
  exact strictConsensus fun d : R => rooting T a d.val (hr d.property)

private lemma mem_consensus (hr : R ⊆ clusterSet T a) (hne : R.Nonempty) :
    C ∈ (consensus T a R hr hne).1 ↔ ∀ D, ∀ hd : D ∈ R, C ∈ (rooting T a D (hr hd)).1 := by
  let _ : Nonempty ↥R := nonempty_coe_sort.mpr hne
  unfold consensus
  rw [mem_strictConsensus]
  exact ⟨fun h D hd => h ⟨D, hd⟩, fun h i => h i.val i.property⟩

private lemma below_side (hd : D ∈ clusterSet T a) (hc : C ∈ (rooting T a D hd).1)
    (hn : C ≠ univ) :
    ((rooting T a D hd).1.filter (· ⊆ C)) = (edgeSplits T).filter (· ⊆ C) := by
  have h := ((mem_rooting hd).mp hc).resolve_left hn
  ext E
  rw [mem_filter, mem_filter, mem_rooting hd]
  constructor
  · rintro ⟨rfl | ⟨he, -⟩, hs⟩
    · exact (hn (Subset.antisymm (subset_univ C) hs)).elim
    · exact ⟨he, hs⟩
  · exact fun ⟨he, hs⟩ => ⟨Or.inr ⟨he, h.2.imp (hs.trans ·) (hs.trans ·)⟩, hs⟩

private lemma common_subtree (hr : R ⊆ clusterSet T a) (hne : R.Nonempty)
    (hc : C ∈ (consensus T a R hr hne).1) (hn : C ≠ univ) (hd : D ∈ R) :
    ((consensus T a R hr hne).1.filter (· ⊆ C)) =
      ((rooting T a D (hr hd)).1.filter (· ⊆ C)) := by
  have h := (mem_consensus hr hne).mp hc
  rw [below_side (hr hd) (h D hd) hn]
  ext E
  rw [mem_filter, mem_consensus hr hne]
  constructor
  · rintro ⟨he, hs⟩
    rw [← below_side (hr hd) (h D hd) hn]
    exact mem_filter.mpr ⟨he D hd, hs⟩
  · intro he
    refine ⟨fun F hf => ?_, (mem_filter.mp he).2⟩
    rw [← below_side (hr hf) (h F hf) hn] at he
    exact (mem_filter.mp he).1

-- In a rooted hierarchy the two sides of an edge cannot both be clusters unless
-- they are children of the root itself.
private lemma other_side_absent (hh : IsHierarchy univ H) (hp : P ∈ belowRoot H)
    (he : E ∈ children H P) : Eᶜ ∉ H := by
  obtain ⟨hne, hpH, -⟩ := mem_belowRoot.mp hp
  obtain ⟨heH, hep, -⟩ := mem_children.mp he
  intro hcompl
  rcases hh.2.2.2 P hpH Eᶜ hcompl with h | h | h
  · obtain ⟨x, hx⟩ := (hh.2.1 E heH).1
    exact mem_compl.mp (h (hep.subset hx)) hx
  · apply hne
    apply Subset.antisymm (subset_univ P)
    rw [← Finset.union_compl E]
    exact union_subset hep.subset h
  · exact hep.not_subset (disjoint_compl_right_iff.mp h)

private lemma count_excluded (hh : IsBinaryHierarchy univ H) (ha : A ⊆ belowRoot H)
    (a : X) : (excluded a H A).card = A.card * 2 := by
  have hp {P : Finset X} (h : P ∈ A) := (mem_belowRoot.mp (ha h)).2.1
  have hd : (A : Set (Finset X)).PairwiseDisjoint (children H) := by
    intro P hP Q hQ hne
    refine disjoint_left.mpr fun E he hf => hne ?_
    exact ((child_iff hh (hp hP)).mp he).2.unique ((child_iff hh (hp hQ)).mp hf).2
  have hi : Set.InjOn (nameEdge a) (A.biUnion (children H) : Finset (Finset X)) := by
    intro D hD E hE heq
    obtain ⟨P, hP, hdP⟩ := mem_biUnion.mp hD
    obtain ⟨Q, hQ, heQ⟩ := mem_biUnion.mp hE
    have hno := other_side_absent (IsBinaryHierarchy.isHierarchy hh) (ha hP) hdP
    have heH := (mem_children.mp heQ).1
    by_cases h : a ∈ D <;> by_cases h' : a ∈ E <;>
      simp only [nameEdge, h, h', ↓reduceIte] at heq
    · exact compl_injective heq
    · exact (hno (heq.symm ▸ heH)).elim
    · exact (hno (by rw [heq, compl_compl]; exact heH)).elim
    · exact heq
  rw [excluded, card_image_of_injOn hi, card_biUnion hd]
  have hc (P) (hP : P ∈ A) : (children H P).card = 2 :=
    binary_children hh (mem_erase.mp (ha hP)).2
  rw [sum_congr rfl hc, sum_const, smul_eq_mul]

private lemma name_mem (a : X) (he : E ∈ edgeSplits T) : nameEdge a E ∈ clusterSet T a := by
  rw [clusterSet_eq_filter]
  by_cases h : a ∈ E
  · simpa only [nameEdge, h, ↓reduceIte, mem_filter, notMem_compl] using And.intro
      (compl_mem_edgeSplits he) h
  · simpa [nameEdge, h] using he

private lemma excluded_subset (hs : ∀ C ∈ H, C ≠ univ → C ∈ edgeSplits T)
    (a : X) : excluded a H A ⊆ clusterSet T a := by
  intro D hd
  obtain ⟨E, he, rfl⟩ := mem_image.mp hd
  obtain ⟨P, -, hep⟩ := mem_biUnion.mp he
  obtain ⟨heH, heP, -⟩ := mem_children.mp hep
  exact name_mem a (hs E heH (fun h => heP.not_subset (h ▸ subset_univ P)))

private lemma separates_child (hh : IsHierarchy univ H) (he : E ∈ children H P) (a : X) :
    ¬ (P ⊆ nameEdge a E ∨ P ⊆ (nameEdge a E)ᶜ) := by
  obtain ⟨heH, hep, -⟩ := mem_children.mp he
  obtain ⟨x, hx⟩ := (hh.2.1 E heH).1
  have h₁ := hep.not_subset
  have h₂ : ¬ P ⊆ Eᶜ := fun h => mem_compl.mp (h (hep.subset hx)) hx
  by_cases h : a ∈ E <;> simp [nameEdge, h, h₁, h₂]

private lemma count_below (hh : IsBinaryHierarchy univ H) (hx : 1 < Fintype.card X) :
    (belowRoot H).card + 2 = Fintype.card X := by
  have he : H.filter (fun C => ¬ 1 < C.card) = univ.image (fun x : X => ({x} : Finset X)) := by
    ext C
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨hc, hn⟩
      have hp := (hh.2.1 C hc).1.card_pos
      obtain ⟨x, he⟩ := card_eq_one.mp (show C.card = 1 by omega)
      exact ⟨x, mem_univ _, he.symm⟩
    · rintro ⟨x, hx', rfl⟩
      exact ⟨hh.2.2.1 x hx', by simp⟩
  have hroot : univ ∈ internalNodes H := mem_internalNodes.mpr ⟨hh.1, by simpa⟩
  have hn := card_filter_add_card_filter_not (s := H) (fun C => 1 < C.card)
  rw [he, card_image_of_injective _ Finset.singleton_injective, card_univ] at hn
  have ht := IsBinaryHierarchy.card_add_one hh
  rw [card_univ] at ht
  have h := card_erase_add_one hroot
  unfold belowRoot internalNodes at *
  omega

private lemma root_count (hh : IsHierarchy univ H) (hx : 1 < Fintype.card X) :
    (belowRoot H).card + 1 = (internalNodes H).card :=
  card_erase_add_one (mem_internalNodes.mpr ⟨hh.1, by simpa⟩)

private lemma proper_split (hd : D ∈ clusterSet T a) (C : Finset X)
    (hc : C ∈ (rooting T a D hd).1) (hn : C ≠ univ) : C ∈ edgeSplits T :=
  (((mem_rooting hd).mp hc).resolve_left hn).1

private lemma upper_bound (hr : R ⊆ clusterSet T a) (hne : R.Nonempty) :
    (internalNodes (consensus T a R hr hne).1).card ≤ Fintype.card X - 1 - R.card / 2 := by
  let S := consensus T a R hr hne
  let A := belowRoot S.1
  let D := hne.choose
  have hd : D ∈ R := hne.choose_spec
  let H := (rooting T a D (hr hd)).1
  have hb : IsBinaryHierarchy univ H := binary_root (hr hd)
  have ha : A ⊆ belowRoot H := by
    intro P hp
    obtain ⟨hn, hc, hs⟩ := mem_belowRoot.mp hp
    exact mem_belowRoot.mpr ⟨hn, (mem_consensus hr hne).mp hc D hd, hs⟩
  have hdis : Disjoint R (excluded a H A) := by
    apply disjoint_left.mpr
    intro E he he'
    obtain ⟨F, hf, rfl⟩ := mem_image.mp he'
    obtain ⟨P, hp, hfP⟩ := mem_biUnion.mp hf
    obtain ⟨hn, hc, -⟩ := mem_belowRoot.mp hp
    have h := (mem_consensus hr hne).mp hc _ he
    exact separates_child (IsBinaryHierarchy.isHierarchy hb) hfP a
      ((((mem_rooting (hr he)).mp h).resolve_left hn).2)
  have hsize := card_le_card (union_subset hr (excluded_subset (A := A)
    (proper_split (hr hd)) a))
  rw [card_union_of_disjoint hdis, count_excluded hb ha] at hsize
  have htot := card_clusters T a
  have hx : 1 < Fintype.card X := by omega
  have hcard : A.card + 1 = (internalNodes S.1).card := root_count S.2 hx
  change (internalNodes S.1).card ≤ _
  omega

-- Taking the smallest remaining cluster at each step keeps the chosen family
-- closed under descent, including when several clusters have the same size.
omit [Fintype X] [DecidableEq X] in
private lemma initial_family (H : Finset (Finset X)) (m : ℕ) (hm : m ≤ H.card) :
    ∃ A ⊆ H, A.card = m ∧ ∀ C ∈ A, ∀ P ∈ H, P ⊆ C → P ∈ A := by
  classical
  induction m with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ m ih =>
    obtain ⟨A, ha, hc, hdown⟩ := ih (by omega)
    obtain ⟨D, hd, hd'⟩ := exists_mem_notMem_of_card_lt_card (s := A) (t := H) (by omega)
    obtain ⟨E, he, hmin⟩ := (H \ A).exists_min_image card ⟨D, mem_sdiff.mpr ⟨hd, hd'⟩⟩
    obtain ⟨heH, heA⟩ := mem_sdiff.mp he
    refine ⟨insert E A, insert_subset_iff.mpr ⟨heH, ha⟩, by rw [card_insert_of_notMem heA, hc], ?_⟩
    intro C hC P hp hpc
    rcases mem_insert.mp hC with rfl | hC
    · by_cases h : P ∈ A
      · exact mem_insert_of_mem h
      · exact mem_insert.mpr (.inl (eq_of_subset_of_card_le hpc
          (hmin P (mem_sdiff.mpr ⟨hp, h⟩))))
    · exact mem_insert_of_mem (hdown C hC P hp hpc)

private lemma sharp (T : UnrootedBinaryTree X) (a : X) (k : ℕ) (hk : 0 < k)
    (hle : k ≤ (clusterSet T a).card) :
    ∃ R : Finset (Finset X), ∃ hr : R ⊆ clusterSet T a, ∃ hne : R.Nonempty, R.card = k ∧
      (internalNodes (consensus T a R hr hne).1).card = Fintype.card X - 1 - k / 2 := by
  have htot := card_clusters T a
  have hx : 1 < Fintype.card X := by omega
  obtain ⟨D, hd⟩ := card_pos.mp (hk.trans_le hle)
  let H := (rooting T a D hd).1
  have hb : IsBinaryHierarchy univ H := binary_root hd
  have hcount := count_below hb hx
  let m := Fintype.card X - 2 - k / 2
  obtain ⟨A, ha, hm, hdown⟩ := initial_family (belowRoot H) m (by unfold m; omega)
  have hcut : excluded a H A ⊆ clusterSet T a := excluded_subset (proper_split hd) a
  have hroom := card_sdiff_add_card_eq_card hcut
  rw [count_excluded hb ha, hm] at hroom
  obtain ⟨R, hr', hrk⟩ := exists_subset_card_eq
    (show k ≤ (clusterSet T a \ excluded a H A).card by unfold m at hroom; omega)
  have hr : R ⊆ clusterSet T a := fun _ h => (mem_sdiff.mp (hr' h)).1
  have hne : R.Nonempty := card_pos.mp (hrk.symm ▸ hk)
  refine ⟨R, hr, hne, hrk, le_antisymm (hrk ▸ upper_bound hr hne) ?_⟩
  have hkeep : A ⊆ belowRoot (consensus T a R hr hne).1 := by
    intro C hc
    obtain ⟨hn, hcH, hsize⟩ := mem_belowRoot.mp (ha hc)
    have hs : ∀ P ∈ belowRoot H, P ∈ edgeSplits T := by
      intro P hp
      exact proper_split hd P (mem_belowRoot.mp hp).2.1 (mem_belowRoot.mp hp).1
    have hbelow : ∀ E ∈ edgeSplits T, E ⊆ C → E ∈ H := by
      intro E he hec
      have hmem : E ∈ (edgeSplits T).filter (· ⊆ C) := mem_filter.mpr ⟨he, hec⟩
      rw [← below_side hd hcH hn] at hmem
      exact (mem_filter.mp hmem).1
    refine mem_belowRoot.mpr ⟨hn, (mem_consensus hr hne).mpr ?_, hsize⟩
    intro E he
    refine (mem_rooting (hr he)).mpr (.inr ⟨hs C (ha hc), ?_⟩)
    exact survives hb hs hbelow ha (hdown C hc) hc (hr he) (mem_sdiff.mp (hr' he)).2
  have hl := card_le_card hkeep
  have he := root_count (consensus T a R hr hne).2 hx
  unfold m at hm
  omega

-- The edge side missing a is a faithful name for the unordered edge: construct
-- an injection back to edges and count by degrees for surjectivity.
private lemma edge_names (T : UnrootedBinaryTree X) (a : X) :
    ∃ e : ↥(clusterSet T a) ≃ T.G.edgeSet, ∀ D, ∃ p v : T.V,
      (e D).val = s(p, v) ∧ edgeSide T p v = D.val := by
  have hw (D : ↥(clusterSet T a)) : ∃ p v : T.V, T.G.Adj p v ∧ edgeSide T p v = D.val := by
    obtain ⟨⟨p, v⟩, h, he⟩ := mem_image.mp (mem_edgeSplits_of_mem_clusterSet D.property)
    exact ⟨p, v, (mem_filter.mp h).2, he⟩
  choose p v hadj hside using hw
  let e : ↥(clusterSet T a) → T.G.edgeSet := fun D =>
    ⟨s(p D, v D), (T.G.mem_edgeSet).mpr (hadj D)⟩
  have hinj : Function.Injective e := by
    intro D E he
    have he' : s(p D, v D) = s(p E, v E) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp he' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Subtype.ext (by rw [← hside D, ← hside E, h₁, h₂])
    · have ha := notMem_of_mem_clusterSet T a D.property
      have hb := notMem_of_mem_clusterSet T a E.property
      rw [← hside D, h₁, h₂, ← compl_edgeSide T (hadj E), hside E] at ha
      exact (ha (mem_compl.mpr hb)).elim
  have hcard : Fintype.card ↥(clusterSet T a) = Fintype.card T.G.edgeSet := by
    have hd (u : T.V) : T.G.degree u + (if T.G.degree u = 1 then 2 else 0) = 3 := by
      split
      · omega
      · next hn => rw [T.degree_eq_three u hn, add_zero]
    have hs := sum_congr (s₁ := univ) rfl (fun u _ => hd u)
    rw [sum_add_distrib, T.G.sum_degrees_eq_twice_card_edges, ← sum_filter, sum_const,
      sum_const, smul_eq_mul, smul_eq_mul, card_univ] at hs
    have hL := Fintype.card_congr T.label
    rw [Fintype.card_subtype] at hL
    have hV := T.isTree.card_edgeFinset
    have hc := card_clusters T a
    have he : T.G.edgeFinset.card = Fintype.card T.G.edgeSet := Set.toFinset_card _
    rw [Fintype.card_coe]
    omega
  refine ⟨Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨hinj, hcard⟩),
    fun D => ⟨p D, v D, rfl, hside D⟩⟩

private lemma named_subset (hd : D ∈ clusterSet T a) (he : E ∈ clusterSet T a)
    (eq : rooting T a D hd = rooting T a E he) : E ⊆ D := by
  have hd' := mem_edgeSplits_of_mem_clusterSet hd
  have hc : Dᶜ ∈ (rooting T a D hd).1 :=
    (mem_rooting hd).mpr (.inr ⟨compl_mem_edgeSplits hd', .inr Subset.rfl⟩)
  rw [eq, mem_rooting he] at hc
  have ha := mem_compl.mpr (notMem_of_mem_clusterSet T a hd)
  rcases hc with h | ⟨-, h | h⟩
  · obtain ⟨x, hx⟩ := (isBinaryHierarchy_clusterSet T a).2.1 D hd |>.1
    exact (mem_compl.mp (show x ∈ Dᶜ by rw [h]; exact mem_univ x) hx).elim
  · exact (notMem_of_mem_clusterSet T a he (h ha)).elim
  · exact Finset.compl_subset_compl.mp h

private lemma conserved (hr : R ⊆ clusterSet T a) (hne : R.Nonempty)
    (hc : C ∈ internalNodes (consensus T a R hr hne).1) (hn : C ≠ univ) :
    (children (consensus T a R hr hne).1 C).card = 2 ∧
      ∀ D, ∀ hd : D ∈ R, ((consensus T a R hr hne).1.filter (· ⊆ C)) =
        ((rooting T a D (hr hd)).1.filter (· ⊆ C)) := by
  obtain ⟨hC, hsize⟩ := mem_internalNodes.mp hc
  have heq (D : Finset X) (hd : D ∈ R) := common_subtree hr hne hC hn hd
  refine ⟨?_, heq⟩
  let D := hne.choose
  have hd : D ∈ R := hne.choose_spec
  let H := (rooting T a D (hr hd)).1
  have hb : IsBinaryHierarchy univ H := binary_root (hr hd)
  have hmem {E : Finset X} (h : E ⊂ C) : E ∈ (consensus T a R hr hne).1 ↔ E ∈ H := by
    have := Finset.ext_iff.mp (heq D hd) E
    simpa only [mem_filter, h.subset, and_true, H] using this
  have hch : children (consensus T a R hr hne).1 C = children H C := by
    ext E
    rw [mem_children, mem_children]
    exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨(hmem h₂).mp h₁, h₂, fun F hf hfc =>
      h₃ F ((hmem hfc).mpr hf) hfc⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨(hmem h₂).mpr h₁, h₂,
        fun F hf hfc => h₃ F ((hmem hfc).mp hf) hfc⟩⟩
  rw [hch]
  exact binary_children hb (mem_internalNodes.mpr ⟨(mem_consensus hr hne).mp hC D hd, hsize⟩)

/-- **Strict consensus of optimal gene tree rootings.** Fix an unrooted binary tree `T`
with $n$ labelled leaves. Label the root positions by their edge sides not containing the
reference taxon `a`. These labels correspond bijectively to the edges and yield distinct
rooted trees. Let `cost` give the minimum reconciliation cost at each rooting, for example
with a fixed species tree and fixed event costs. No property of the costs except their
ordering is needed.

The minimizing positions form a nonempty set $R$. Each internal node below the root of
their strict consensus has two children, and its entire family of descendant clusters,
including the node itself, is the same in every minimizing tree. If $k=|R|$, there are at
most $n-1-\lfloor k/2\rfloor$ internal nodes, including the root. For every feasible $k$
some placement of $k$ roots on this same tree attains the bound. Attainment concerns
placements, not the realization of prescribed optima by a particular cost model.

Source: S. Kundu, M. S. Bansal, "On the impact of uncertain gene tree rooting on
duplication-transfer-loss reconciliation", BMC Bioinformatics 19(Suppl 9):290 (2018),
Definitions 1-5, Lemmas 1 and 2, <https://doi.org/10.1186/s12859-018-2269-0>, PMCID PMC6101088.
(not read; unverified) -/
theorem strict_consensus_of_optimal_gene_tree_rootings (T : UnrootedBinaryTree X) (a : X)
    {β : Type*} [LinearOrder β] (cost : Finset X → β) :
    (∃ e : ↥(clusterSet T a) ≃ T.G.edgeSet, ∀ D, ∃ p v : T.V,
      (e D).val = s(p, v) ∧ edgeSide T p v = D.val) ∧
    Function.Injective (fun D : ↥(clusterSet T a) => rooting T a D.val D.property) ∧
    (let R := (clusterSet T a).filter fun D => ∀ E ∈ clusterSet T a, cost D ≤ cost E
     ∃ hr : R ⊆ clusterSet T a, ∃ hne : R.Nonempty,
       let S := (consensus T a R hr hne).1
       (∀ C ∈ internalNodes S, C ≠ univ → (children S C).card = 2 ∧
         ∀ D, ∀ hd : D ∈ R, S.filter (· ⊆ C) = ((rooting T a D (hr hd)).1.filter (· ⊆ C))) ∧
       (internalNodes S).card ≤ Fintype.card X - 1 - R.card / 2) ∧
    ∀ k : ℕ, 0 < k → k ≤ (clusterSet T a).card →
      ∃ R : Finset (Finset X), ∃ hr : R ⊆ clusterSet T a, ∃ hne : R.Nonempty, R.card = k ∧
        (internalNodes (consensus T a R hr hne).1).card = Fintype.card X - 1 - k / 2 := by
  refine ⟨edge_names T a, ?_, ?_, sharp T a⟩
  · intro D E h
    exact Subtype.ext (Subset.antisymm (named_subset E.property D.property h.symm)
      (named_subset D.property E.property h))
  · intro R
    have hpos : (clusterSet T a).Nonempty := ⟨_, (isBinaryHierarchy_clusterSet T a).1⟩
    obtain ⟨D, hd, hmin⟩ := (clusterSet T a).exists_min_image cost hpos
    have hne : R.Nonempty := ⟨D, mem_filter.mpr ⟨hd, hmin⟩⟩
    have hr : R ⊆ clusterSet T a := filter_subset _ _
    exact ⟨hr, hne, fun _ hc => conserved hr hne hc, upper_bound hr hne⟩

/-- Valid reconciliations supplied for each root edge. An identifier `i` is local to its
edge `e`; the pair `⟨e, i⟩` carries duplication, transfer and loss counts and two labels
at each internal clade. The values at other clades are immaterial.

Source: S. Kundu, M. S. Bansal, "On the impact of uncertain gene tree rooting on
duplication-transfer-loss reconciliation", BMC Bioinformatics 19(Suppl 9):290 (2018),
Definitions 1-5, Lemmas 1 and 2, <https://doi.org/10.1186/s12859-018-2269-0>, PMCID PMC6101088.
(not read; unverified) -/
structure Recs (X σ ι : Type) where
  /-- Valid reconciliation identifiers for the rooting. -/
  valid : Finset X → Finset ι
  /-- Counts of duplications, transfers and losses, in that order. -/
  counts : (Σ _ : Finset X, ι) → Fin 3 → ℕ
  /-- Speciation, duplication or transfer at the clade. -/
  event : (Σ _ : Finset X, ι) → Finset X → Fin 3
  /-- Species-tree node assigned to the clade. -/
  maps : (Σ _ : Finset X, ι) → Finset X → σ

variable {σ ι : Type}

/-- Minimum-cost pairs of a root position in `E` and a valid reconciliation for that
position. The cost is the scalar product of the three event counts with `c`.

Source: S. Kundu, M. S. Bansal, "On the impact of uncertain gene tree rooting on
duplication-transfer-loss reconciliation", BMC Bioinformatics 19(Suppl 9):290 (2018),
Definitions 1-5, Lemmas 1 and 2, <https://doi.org/10.1186/s12859-018-2269-0>, PMCID PMC6101088.
(not read; unverified) -/
noncomputable def optimalPairs (E : Finset (Finset X)) (D : Recs X σ ι) (c : Fin 3 → ℝ) :=
  let all := E.sigma D.valid
  let cost (p : Σ _ : Finset X, ι) := ∑ j, (D.counts p j : ℝ) * c j
  all.filter fun p => ∀ q ∈ all, cost p ≤ cost q

/-- Relative frequency of a label `v` at clade `C` in the finite population `P` of
rooting–reconciliation pairs. Use `D.event` for the event distribution and `D.maps` for
the species mapping distribution. Each pair counts once, even if its labels repeat.
The value on an empty population is zero.

Source: S. Kundu, M. S. Bansal, "On the impact of uncertain gene tree rooting on
duplication-transfer-loss reconciliation", BMC Bioinformatics 19(Suppl 9):290 (2018),
Definitions 1-5, Lemmas 1 and 2, <https://doi.org/10.1186/s12859-018-2269-0>, PMCID PMC6101088.
(not read; unverified) -/
noncomputable def frequency {α : Type} [DecidableEq α] (P : Finset (Σ _ : Finset X, ι))
    (g : (Σ _ : Finset X, ι) → Finset X → α) (C : Finset X) (v : α) : ℝ :=
  ((P.filter fun p => g p C = v).card : ℝ) / P.card

omit [Fintype X] in
private lemma frequency_counts {α : Type} [DecidableEq α] [Fintype α]
    {P : Finset (Σ _ : Finset X, ι)} (hp : P.Nonempty)
    (g : (Σ _ : Finset X, ι) → Finset X → α) (C : Finset X) :
    (∑ v, frequency P g C v) = 1 ∧ ∀ v, 0 ≤ frequency P g C v ∧
      frequency P g C v = (∑ e ∈ P.image Sigma.fst,
        ((P.filter fun p => g p C = v ∧ p.1 = e).card : ℝ)) / P.card := by
  unfold frequency
  constructor
  · simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum]
    rw [← div_eq_mul_inv, div_eq_iff (Nat.cast_ne_zero.mpr hp.card_pos.ne'), one_mul]
    exact congrArg Nat.cast (card_eq_sum_card_fiberwise (s := P) (t := univ)
      (f := fun p => g p C) (fun _ _ => mem_univ _)).symm
  · intro v
    refine ⟨by positivity, ?_⟩
    have he := card_eq_sum_card_fiberwise (s := P.filter fun p => g p C = v)
      (t := P.image Sigma.fst) (f := Sigma.fst)
      (fun _ h => mem_image_of_mem _ (mem_filter.mp h).1)
    simp only [filter_filter] at he
    rw [← Nat.cast_sum, he]

/-- **Consensus reconciliation.** For an unrooted binary gene tree `T`, suppose each
root position admits at least one valid reconciliation. The edges of the globally optimal
pairs are precisely the minimizers of the per-edge minimum cost `d`. At every internal
consensus clade, including the root, every optimal pair has the corresponding internal
node. Its event and species mapping distributions each sum to one and have as numerators
the counts summed over all minimizing rootings, not a count of distinct labels or an
average giving each rooting equal weight. On a proper internal clade the same statement
applies to all internal nodes of its conserved subtree.

Source: S. Kundu, M. S. Bansal, "On the impact of uncertain gene tree rooting on
duplication-transfer-loss reconciliation", BMC Bioinformatics 19(Suppl 9):290 (2018),
Definitions 1-5, Lemmas 1 and 2, <https://doi.org/10.1186/s12859-018-2269-0>, PMCID PMC6101088.
(not read; unverified) -/
theorem reconciliation_summary [Fintype σ] [DecidableEq σ] (T : UnrootedBinaryTree X)
    (a : X) (D : Recs X σ ι) (c : Fin 3 → ℝ)
    (hv : ∀ e ∈ clusterSet T a, (D.valid e).Nonempty) :
    let E := clusterSet T a
    let cost (p : Σ _ : Finset X, ι) := ∑ j, (D.counts p j : ℝ) * c j
    let P := optimalPairs E D c
    let R := P.image Sigma.fst
    P.Nonempty ∧ (∃ d : Finset X → ℝ,
      (∀ e ∈ E, ∃ i ∈ D.valid e, cost ⟨e, i⟩ = d e ∧ ∀ j ∈ D.valid e, d e ≤ cost ⟨e, j⟩) ∧
      R = E.filter fun e => ∀ f ∈ E, d e ≤ d f) ∧
    ∃ hr : R ⊆ E, ∃ hn : R.Nonempty, ∀ C ∈ internalNodes (consensus T a R hr hn).1,
      (∀ p ∈ P, ∃ he : p.1 ∈ E, C ∈ internalNodes (rooting T a p.1 he).1) ∧
      ((∑ v, frequency P D.event C v) = 1 ∧ ∀ v, 0 ≤ frequency P D.event C v ∧
        frequency P D.event C v = (∑ e ∈ R,
          ((P.filter fun p => D.event p C = v ∧ p.1 = e).card : ℝ)) / P.card) ∧
      ((∑ v, frequency P D.maps C v) = 1 ∧ ∀ v, 0 ≤ frequency P D.maps C v ∧
        frequency P D.maps C v = (∑ e ∈ R,
          ((P.filter fun p => D.maps p C = v ∧ p.1 = e).card : ℝ)) / P.card) := by
  intro E cost P R
  have hall : (E.sigma D.valid).Nonempty := by
    have h := (isBinaryHierarchy_clusterSet T a).1
    exact sigma_nonempty.mpr ⟨_, h, hv _ h⟩
  obtain ⟨p, hp, hmin⟩ := (E.sigma D.valid).exists_min_image cost hall
  have hP : P.Nonempty := ⟨p, mem_filter.mpr ⟨hp, hmin⟩⟩
  have hR : R ⊆ E := by
    intro e he
    obtain ⟨q, hq, rfl⟩ := mem_image.mp he
    exact (mem_sigma.mp (mem_filter.mp hq).1).1
  have hn : R.Nonempty := hP.image _
  refine ⟨hP, ?_, hR, hn, ?_⟩
  · have hchoice (e : Finset X) : ∃ z : ℝ, e ∈ E → ∃ i ∈ D.valid e,
        cost ⟨e, i⟩ = z ∧ ∀ j ∈ D.valid e, z ≤ cost ⟨e, j⟩ := by
      by_cases he : e ∈ E
      · obtain ⟨i, hi, hm⟩ := (D.valid e).exists_min_image (fun i => cost ⟨e, i⟩) (hv e he)
        exact ⟨_, fun _ => ⟨i, hi, rfl, hm⟩⟩
      · exact ⟨0, fun h => (he h).elim⟩
    choose d hd using hchoice
    refine ⟨d, hd, ?_⟩
    ext e
    rw [mem_filter]
    constructor
    · intro he
      refine ⟨hR he, fun f hf => ?_⟩
      obtain ⟨j, hj, heq, -⟩ := hd f hf
      obtain ⟨⟨e, i⟩, hi, rfl⟩ := mem_image.mp he
      obtain ⟨hi', hglobal⟩ := mem_filter.mp hi
      obtain ⟨he', heI⟩ := mem_sigma.mp hi'
      obtain ⟨-, -, -, hlocal⟩ := hd e he'
      exact (hlocal i heI).trans ((hglobal ⟨f, j⟩ (mem_sigma.mpr ⟨hf, hj⟩)).trans_eq heq)
    · rintro ⟨he, hmin'⟩
      obtain ⟨i, hi, heq, -⟩ := hd e he
      refine mem_image.mpr ⟨⟨e, i⟩, mem_filter.mpr ⟨mem_sigma.mpr ⟨he, hi⟩, ?_⟩, rfl⟩
      intro q hq
      obtain ⟨hf, hj⟩ := mem_sigma.mp hq
      obtain ⟨-, -, -, hlocal⟩ := hd q.1 hf
      exact heq.trans_le ((hmin' q.1 hf).trans (hlocal _ hj))
  · intro C hc
    refine ⟨?_, frequency_counts hP D.event C, frequency_counts hP D.maps C⟩
    intro q hq
    obtain ⟨hm, hsize⟩ := mem_internalNodes.mp hc
    have he : q.1 ∈ R := mem_image_of_mem Sigma.fst hq
    exact ⟨hR he, mem_internalNodes.mpr ⟨(mem_consensus hR hn).mp hm _ he, hsize⟩⟩

end Domains.Biology.Phylogenetics.OptimalRootingConsensus
