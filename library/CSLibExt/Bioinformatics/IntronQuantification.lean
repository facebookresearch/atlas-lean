/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.IntronClusters
public import Mathlib.Algebra.Field.Rat
public import MathlibExt.Combinatorics.SimpleGraph.Connectivity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Filtering and quantifying intron clusters

Li et al., *Annotation-free quantification of RNA splicing using LeafCutter*, Nature Genetics 50
(2018), 151–158, Fig. 1 and Online Methods, “Identifying alternatively excised introns”
(doi:10.1038/s41588-017-0004-9). The input is one overlap group on one strand; the counts have
already been obtained from split reads. Filtering uses counts pooled across samples. A sample's
raw excision proportions, in contrast, use its own total within one retained cluster.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.IntronClusters

instance {Site : Type*} [DecidableEq Site] (s : Set (Site × Site)) :
    DecidableRel (junctionGraph s).Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (u.val.1 = v.val.1 ∨ u.val.2 = v.val.2)))

/-- The intron labels belonging to a component of a finite observed group. Search from a
representative by breadth-first search: connected representatives reach the same vertices. -/
def componentIntrons {Site : Type*} [DecidableEq Site] {s : Finset (Site × Site)}
    (C : (junctionGraph (s : Set (Site × Site))).ConnectedComponent) : Finset (Site × Site) :=
  let G := junctionGraph (s : Set (Site × Site))
  (C.lift G.reachableFinset (fun _ _ p _ ↦ by
    ext j
    simp only [SimpleGraph.mem_reachableFinset]
    exact ⟨p.reachable.symm.trans, p.reachable.trans⟩)).map (.subtype _)

/-- Breadth-first search returns exactly the introns in the component's support. -/
theorem mem_componentIntrons_iff {Site : Type*} [DecidableEq Site] {s : Finset (Site × Site)}
    (C : (junctionGraph (s : Set (Site × Site))).ConnectedComponent) (j : s) :
    j.val ∈ componentIntrons (s := s) C ↔ j ∈ C.supp := by
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h u =>
    let G := junctionGraph (s : Set (Site × Site))
    apply (Finset.mem_map' (Function.Embedding.subtype (· ∈ (s : Set (Site × Site))))
      (a := j) (s := G.reachableFinset u)).trans
    rw [SimpleGraph.mem_reachableFinset, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq]
    exact SimpleGraph.reachable_comm

/-- The retained components as finite sets of intron labels. A vertex with no neighbor is
skipped; different vertices in one component give the same set of labels. -/
def clusterIntrons {Site : Type*} [DecidableEq Site] (s : Finset (Site × Site)) :
    Finset (Finset (Site × Site)) :=
  (s.attach.filter fun u ↦ ∃ v : s, (junctionGraph (s : Set (Site × Site))).Adj u v).image
    fun u ↦ componentIntrons (s := s)
      ((junctionGraph (s : Set (Site × Site))).connectedComponentMk u)

/-- The finite cluster representation contains exactly the retained graph components. -/
theorem mem_clusterIntrons_iff {Site : Type*} [DecidableEq Site] {s B : Finset (Site × Site)} :
    B ∈ clusterIntrons s ↔
      ∃ C ∈ clusters (s : Set (Site × Site)), componentIntrons (s := s) C = B := by
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
    exact ⟨_, (mem_clusters_iff_has_neighbor u).mpr (Finset.mem_filter.mp hu).2, rfl⟩
  · rintro ⟨C, hC, rfl⟩
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h u => exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
        ⟨Finset.mem_attach _ _, (mem_clusters_iff_has_neighbor u).mp hC⟩, rfl⟩

/-- Each reported cluster contains only introns in the current group. -/
theorem subset_of_mem_clusterIntrons {Site : Type*} [DecidableEq Site] {s B : Finset (Site × Site)}
    (h : B ∈ clusterIntrons s) : B ⊆ s := by
  obtain ⟨C, _, rfl⟩ := mem_clusterIntrons_iff.mp h
  exact fun _ hj ↦ Finset.property_of_mem_map_subtype _ hj

/-- Lower bounds on reads pooled across samples and on the share of a cluster's pooled total. -/
structure Thresholds where
  /-- Minimum pooled count (inclusive). -/
  minReads : ℕ := 30
  /-- Minimum fraction (inclusive); the default is 0.1 percent. -/
  minFraction : ℚ≥0 := 1 / 1000

/-- One simultaneous filtering round. Use each cluster's total *before* any deletions, then
recompute components on the surviving labels and discard the new singletons. -/
def filterRound {Site : Type*} [DecidableEq Site] (t : Thresholds) (pooled : Site × Site → ℕ)
    (s : Finset (Site × Site)) : Finset (Site × Site) :=
  let kept := (clusterIntrons s).biUnion fun B ↦ B.filter fun j ↦
    t.minReads ≤ pooled j ∧ t.minFraction * (∑ k ∈ B, pooled k : ℕ) ≤ (pooled j : ℚ≥0)
  (clusterIntrons kept).biUnion id

/-- A filtering round only deletes introns. -/
theorem filterRound_subset {Site : Type*} [DecidableEq Site] (t : Thresholds)
    (pooled : Site × Site → ℕ) (s : Finset (Site × Site)) : filterRound t pooled s ⊆ s := by
  apply Finset.biUnion_subset.mpr
  intro B hB j hj
  have h := subset_of_mem_clusterIntrons hB hj
  obtain ⟨A, hA, ha⟩ := Finset.mem_biUnion.mp h
  exact subset_of_mem_clusterIntrons hA (Finset.mem_filter.mp ha).1

/-- Starting at round zero (the input), the intron set is constant from some round `n ≤ #s`
onwards. This bounds changing rounds, not an additional evaluation to test for equality. -/
theorem filterRound_stabilises {Site : Type*} [DecidableEq Site] (t : Thresholds)
    (pooled : Site × Site → ℕ) (s : Finset (Site × Site)) :
    ∃ n ≤ s.card, ∀ m ≥ n, (filterRound t pooled)^[m] s = (filterRound t pooled)^[n] s := by
  let f := filterRound t pooled
  let A (m : ℕ) := f^[m] s
  have step (m : ℕ) : A (m + 1) = f (A m) := Function.iterate_succ_apply' f m s
  have sub : Antitone A := antitone_nat_of_succ_le fun m ↦ by
    rw [step]
    exact filterRound_subset t pooled _
  have cards : Antitone (fun m ↦ (A m).card) := Finset.card_mono.comp_antitone sub
  obtain ⟨n, hn, h⟩ := Nat.stabilises_of_antitone cards (by
    intro m eqCards
    have eqSets := Finset.eq_of_subset_of_card_le (sub (Nat.le_succ m)) eqCards.le
    exact congrArg Finset.card (by simpa only [step m, step (m + 1)] using
      (congrArg f eqSets.symm) : A (m + 1) = A (m + 2)))
  exact ⟨n, hn, fun m hm ↦ Finset.eq_of_subset_of_card_le (sub hm) (h m hm).ge⟩

/-- Run at most `fuel` filtering rounds, returning immediately on an unchanged set. At zero
fuel no pass is performed; `filterRound_stabilises` provides sufficient fuel for any input. -/
def filterIntrons {Site : Type*} [DecidableEq Site] (t : Thresholds) (pooled : Site × Site → ℕ) :
    ℕ → Finset (Site × Site) → Finset (Site × Site)
  | 0, s => s
  | n + 1, s =>
    let next := filterRound t pooled s
    if next = s then s else filterIntrons t pooled n next

/-- Stopping early agrees with taking the specified number of full rounds. -/
theorem filterIntrons_eq_iterate {Site : Type*} [DecidableEq Site] (t : Thresholds)
    (pooled : Site × Site → ℕ) (fuel : ℕ) (s : Finset (Site × Site)) :
    filterIntrons t pooled fuel s = (filterRound t pooled)^[fuel] s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [filterIntrons, Function.iterate_succ_apply]
    dsimp only
    split
    · rename_i h
      rw [h, Function.iterate_fixed h]
    · exact ih _

/-- At the cardinality bound the returned set is fixed by one more filtering round. -/
theorem filterRound_filterIntrons {Site : Type*} [DecidableEq Site] (t : Thresholds)
    (pooled : Site × Site → ℕ) (s : Finset (Site × Site)) :
    filterRound t pooled (filterIntrons t pooled s.card s) = filterIntrons t pooled s.card s := by
  rw [filterIntrons_eq_iterate, ← Function.iterate_succ_apply' (filterRound t pooled) s.card s]
  obtain ⟨n, hn, h⟩ := filterRound_stabilises t pooled s
  exact (h _ (hn.trans (Nat.le_succ _))).trans (h _ hn).symm

/-- The final non-singleton clusters. Pool all sample rows and run the filtering procedure
with enough fuel to reach the first unchanged intron set. -/
def filteredClusters {Site : Type*} {Sample : Type*} [DecidableEq Site] [Fintype Sample]
    (t : Thresholds) (reads : Sample → Site × Site → ℕ) (s : Finset (Site × Site)) :
    Finset (Finset (Site × Site)) :=
  clusterIntrons (filterIntrons t (fun j ↦ ∑ i, reads i j) s.card s)

/-- Raw counts for one sample; the index type consists of the introns in its cluster. -/
structure SampleCounts (ι : Type*) where
  /-- Observed number of reads supporting each intron. -/
  count : ι → ℕ

/-- The sample row for a retained cluster is the restriction of the original read counts,
including when all of these counts are zero. -/
def quantify {Site : Type*} {Sample : Type*} [DecidableEq Site] [Fintype Sample] (t : Thresholds)
    (reads : Sample → Site × Site → ℕ) (s : Finset (Site × Site))
    (B : filteredClusters t reads s) (i : Sample) : SampleCounts B.val :=
  ⟨fun j ↦ reads i j.val⟩

namespace SampleCounts

/-- Total reads in this sample for the introns of this cluster. -/
def total {ι : Type*} [Fintype ι] (row : SampleCounts ι) : ℕ := ∑ j, row.count j

/-- Empirical shares of the sample total. A zero-total sample has no proportion vector;
this specifies raw ratios, not an imputation rule. -/
def proportions {ι : Type*} [Fintype ι] (row : SampleCounts ι) : Option (ι → ℚ≥0) :=
  if row.total = 0 then none else some fun j ↦ (row.count j : ℚ≥0) / row.total

/-- No proportions are defined precisely when every read count in the row is zero. -/
theorem proportions_eq_none_iff {ι : Type*} [Fintype ι] (row : SampleCounts ι) :
    row.proportions = none ↔ ∀ j, row.count j = 0 := by
  simp [proportions, total, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _]

/-- When the raw proportion vector exists, its entries sum to one. -/
theorem sum_proportions {ι : Type*} [Fintype ι] (row : SampleCounts ι) {p : ι → ℚ≥0}
    (hp : row.proportions = some p) : ∑ j, p j = 1 := by
  unfold proportions at hp
  split at hp
  · contradiction
  · rename_i h
    cases hp
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact div_self (Nat.cast_ne_zero.mpr h)

end SampleCounts

end Cslib.Bioinformatics.IntronClusters
