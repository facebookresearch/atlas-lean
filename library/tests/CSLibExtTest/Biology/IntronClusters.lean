/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Biology.IntronClusters

/-!
# Split-read intron clustering tests

A reverse-strand overlap group contains a three-intron junction chain and an isolated intron.
Reads at the exon-overhang boundary qualify; reads falling short on either side do not.
The tests apply the split-read theorem and check filtering, stabilization, and the count and
proportion vectors of positive-total and zero-total samples.

Source: Y. I. Li et al., "Annotation-free quantification of RNA splicing using LeafCutter",
Nature Genetics 50 (2018), 151–158, Figure 1 and Online Methods, "Identifying alternatively
excised introns", https://doi.org/10.1038/s41588-017-0004-9.
-/

@[expose] public section

namespace CSLibExtTest.Biology.IntronClusters

open Cslib.Bioinformatics.IntronClusters
open WantedExt.Biology.IntronClustersWanted

private def alignments (i : Bool) : Finset (Fin 125) := if i then Finset.univ else ∅

private def intron (r : Fin 125) : ℕ × ℕ :=
  if r.val < 30 then (40, 10)
  else if r.val < 120 then (50, 10)
  else if r.val < 122 then (50, 20)
  else if r.val < 123 then (60, 40)
  else (45, 15)

private def leftOverhang (r : Fin 125) : ℕ := if r.val = 123 then 5 else 6

private def rightOverhang (r : Fin 125) : ℕ := if r.val = 124 then 5 else 6

private def observed : Finset (ℕ × ℕ) := {(40, 10), (50, 10), (50, 20), (60, 40)}

private def counts := splitReadCounts alignments intron leftOverhang rightOverhang 6

private def pooled (j : ℕ × ℕ) : ℕ := ∑ i, counts i j

private theorem strand_fixed :
    ∀ i r, r ∈ alignments i → (fun _ : Fin 125 ↦ true) r = true := by
  intros
  rfl

private theorem observed_iff (j : ℕ × ℕ) :
    j ∈ observed ↔ ∃ i r, r ∈ alignments i ∧
      6 ≤ leftOverhang r ∧ 6 ≤ rightOverhang r ∧ intron r = j := by
  constructor
  · intro hj
    simp only [observed, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact ⟨true, ⟨0, by decide⟩, by decide⟩
    · exact ⟨true, ⟨30, by decide⟩, by decide⟩
    · exact ⟨true, ⟨120, by decide⟩, by decide⟩
    · exact ⟨true, ⟨122, by decide⟩, by decide⟩
  · rintro ⟨i, r, hr, hl, hright, rfl⟩
    cases i with
    | false => simp [alignments] at hr
    | true =>
      have h123 : r.val ≠ 123 := by
        intro h
        simp [leftOverhang, h] at hl
      have h124 : r.val ≠ 124 := by
        intro h
        simp [rightOverhang, h] at hright
      have hlt : r.val < 123 := by omega
      simp only [intron]
      split_ifs <;> simp_all [observed]

private theorem common_site (u : observed) :
    40 ∈ Set.Icc (min u.val.1 u.val.2) (max u.val.1 u.val.2) := by
  have hu := u.property
  simp only [observed, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with h | h | h | h <;> rw [h] <;> decide

private theorem overlap_connected :
    (SimpleGraph.fromRel fun u v : observed ↦
      (Set.Icc (min u.val.1 u.val.2) (max u.val.1 u.val.2) ∩
        Set.Icc (min v.val.1 v.val.2) (max v.val.1 v.val.2)).Nonempty).Preconnected := by
  intro u v
  by_cases h : u = v
  · subst v
    exact .refl u
  · apply SimpleGraph.Adj.reachable
    exact ⟨h, Or.inl ⟨40, common_site u, common_site v⟩⟩

private theorem qualifying_counts :
    pooled (40, 10) = 30 ∧ pooled (50, 10) = 90 ∧ pooled (50, 20) = 2 ∧
      pooled (60, 40) = 1 ∧ pooled (45, 15) = 0 := by
  decide

private theorem observed_support (j : ℕ × ℕ) : j ∈ observed ↔ 0 < pooled j :=
  (intronClusters_from_splitReads alignments intron (fun _ ↦ true) true strand_fixed
    leftOverhang rightOverhang 6 observed observed_iff overlap_connected {}).1 j

private theorem adjacency_cases :
    let a : observed := ⟨(40, 10), by decide⟩
    let b : observed := ⟨(50, 10), by decide⟩
    let c : observed := ⟨(50, 20), by decide⟩
    let d : observed := ⟨(60, 40), by decide⟩
    (junctionGraph (observed : Set (ℕ × ℕ))).Adj a b ∧
    (junctionGraph (observed : Set (ℕ × ℕ))).Adj b c ∧
    ¬ (junctionGraph (observed : Set (ℕ × ℕ))).Adj a c ∧
    ¬ (junctionGraph (observed : Set (ℕ × ℕ))).Adj a d := by
  dsimp only
  simp only [(intronClusters_from_splitReads alignments intron (fun _ ↦ true) true strand_fixed
    leftOverhang rightOverhang 6 observed observed_iff overlap_connected {}).2.1]
  decide

private theorem component_labels
    (C : (junctionGraph (observed : Set (ℕ × ℕ))).ConnectedComponent) (j : ℕ × ℕ) :
    j ∈ componentIntrons (s := observed) C ↔
      ∃ h : j ∈ observed,
        (junctionGraph (observed : Set (ℕ × ℕ))).connectedComponentMk ⟨j, h⟩ = C :=
  (intronClusters_from_splitReads alignments intron (fun _ ↦ true) true strand_fixed
    leftOverhang rightOverhang 6 observed observed_iff overlap_connected {}).2.2.1 observed C j

private theorem cluster_labels (B : Finset (ℕ × ℕ)) :
    B ∈ clusterIntrons observed ↔
      ∃ C : (junctionGraph (observed : Set (ℕ × ℕ))).ConnectedComponent,
        C.supp.Nontrivial ∧ componentIntrons (s := observed) C = B :=
  (intronClusters_from_splitReads alignments intron (fun _ ↦ true) true strand_fixed
    leftOverhang rightOverhang 6 observed observed_iff overlap_connected {}).2.2.2.1 observed B

private theorem default_thresholds :
    ({} : Thresholds).minReads = 30 ∧ ({} : Thresholds).minFraction = 1 / 1000 :=
  (intronClusters_from_splitReads alignments intron (fun _ ↦ true) true strand_fixed
    leftOverhang rightOverhang 6 observed observed_iff overlap_connected {}).2.2.2.2.1

private theorem initial_clusters :
    clusterIntrons observed = {{(40, 10), (50, 10), (50, 20)}} := by
  decide +kernel

private theorem missing_component_label
    (C : (junctionGraph (observed : Set (ℕ × ℕ))).ConnectedComponent) :
    (45, 15) ∉ componentIntrons (s := observed) C := by
  intro hj
  obtain ⟨h, _⟩ := (component_labels C (45, 15)).mp hj
  exact (by decide : (45, 15) ∉ observed) h

private theorem inclusive_fraction :
    filteredClusters { minFraction := 15 / 61 } counts observed =
      {{(40, 10), (50, 10)}} := by
  decide +kernel

private theorem simultaneous_deletion :
    filterRound { minFraction := 1 / 4 } pooled observed = ∅ := by
  decide +kernel

private theorem retained_clusters :
    filteredClusters {} counts observed = {{(40, 10), (50, 10)}} := by
  decide +kernel

private theorem stable_rounds :
    ∃ n ≤ observed.card,
      filterIntrons {} pooled observed.card observed = (filterRound {} pooled)^[n] observed ∧
      filterRound {} pooled (filterIntrons {} pooled observed.card observed) =
        filterIntrons {} pooled observed.card observed ∧
      ∀ m ≥ n, (filterRound {} pooled)^[m] observed =
        filterIntrons {} pooled observed.card observed :=
  (intronClusters_from_splitReads alignments intron (fun _ ↦ true) true strand_fixed
    leftOverhang rightOverhang 6 observed observed_iff overlap_connected {}).2.2.2.2.2.2.1

private def retained : filteredClusters {} counts observed :=
  ⟨{(40, 10), (50, 10)}, by rw [retained_clusters]; simp⟩

private theorem retained_component :
    ∃ C : (junctionGraph
        (filterIntrons {} pooled observed.card observed : Set (ℕ × ℕ))).ConnectedComponent,
      C.supp.Nontrivial ∧
        componentIntrons (s := filterIntrons {} pooled observed.card observed) C =
          retained.val := by
  have h := (intronClusters_from_splitReads alignments intron (fun _ ↦ true) true strand_fixed
    leftOverhang rightOverhang 6 observed observed_iff overlap_connected {}).2.2.2.2.2.2.2.1
      retained.val
  exact h.mp retained.property

private theorem row_counts (i : Bool) :
    let row := quantify {} counts observed retained i
    (∀ j : retained.val, row.count j = counts i j.val) ∧
      row.total = ∑ j : retained.val, counts i j.val := by
  have h := (intronClusters_from_splitReads alignments intron (fun _ ↦ true) true strand_fixed
    leftOverhang rightOverhang 6 observed observed_iff overlap_connected {}).2.2.2.2.2.2.2.2
      retained i
  exact ⟨h.1, h.2.1⟩

private theorem positive_row :
    let row := quantify {} counts observed retained true
    row.total = 120 ∧ row.proportions =
      some (fun j : retained.val ↦ (counts true j.val : ℚ≥0) / row.total) := by
  dsimp only
  have h := (intronClusters_from_splitReads alignments intron (fun _ ↦ true) true strand_fixed
    leftOverhang rightOverhang 6 observed observed_iff overlap_connected {}).2.2.2.2.2.2.2.2
      retained true
  have ht : (quantify {} counts observed retained true).total = 120 := by decide
  have hp : 0 < (quantify {} counts observed retained true).total := by omega
  exact ⟨ht, h.2.2.2.1 hp⟩

private theorem unequal_proportions :
    (quantify {} counts observed retained true).proportions =
      some (fun j : retained.val ↦ if j.val = (40, 10) then 1 / 4 else 3 / 4) := by
  decide +kernel

private theorem zero_row :
    let row := quantify {} counts observed retained false
    row.total = 0 ∧ row.proportions = none ∧ ∀ j : retained.val, row.count j = 0 := by
  dsimp only
  have h := (intronClusters_from_splitReads alignments intron (fun _ ↦ true) true strand_fixed
    leftOverhang rightOverhang 6 observed observed_iff overlap_connected {}).2.2.2.2.2.2.2.2
      retained false
  have ht : (quantify {} counts observed retained false).total = 0 := by decide
  exact ⟨ht, h.2.2.1.mpr ht, h.2.2.2.2 ht⟩

/-- A finite split-read dataset realizes the expected qualifying counts and a rejected intron. -/
private theorem splitRead_regression :
    ∃ (alignments : Bool → Finset (Fin 125)) (intron : Fin 125 → ℕ × ℕ)
      (leftOverhang rightOverhang : Fin 125 → ℕ),
      let y := splitReadCounts alignments intron leftOverhang rightOverhang 6
      let pooled := fun j ↦ ∑ i, y i j
      pooled (40, 10) = 30 ∧ pooled (50, 10) = 90 ∧ pooled (50, 20) = 2 ∧
        pooled (60, 40) = 1 ∧ pooled (45, 15) = 0 :=
  ⟨alignments, intron, leftOverhang, rightOverhang, qualifying_counts⟩

end CSLibExtTest.Biology.IntronClusters
