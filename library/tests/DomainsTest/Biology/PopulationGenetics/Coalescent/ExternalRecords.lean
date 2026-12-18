/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.ExternalRecords

/-!
# Tests for records of provisional lengths

Exercise the clock-driven attachment and the record selector together, and distinguish
threshold events from atoms of the two transition laws.
-/

open Domains.Biology.PopulationGenetics.Coalescent.ExternalRecords

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.ExternalRecords

-- Label 2 persists to height 4. The new clock against edge 2 either beats the
-- permanent-edge clock or rings after edge 2 has already disappeared.
private def race (t : ℝ) : Clocks := fun ij =>
  if ij.1 = 2 then 4 else if ij.2 = 1 then 7 else t

example : attachment (race 3) 1 = (2, 3) := by norm_num [race, attachment, olderEdges, chooseEdge]
example : attachment (race 5) 1 = (1, 7) := by norm_num [race, attachment, olderEdges, chooseEdge]
example : attachment (race 4) 1 = (1, 7) := by norm_num [race, attachment, olderEdges, chooseEdge]
example : exposure [(2, 4)] 6 = 10 := by norm_num [exposure]

-- The permanent edge stays live; a finite edge expires exactly at its attachment height.
private theorem live_at_cutoff : IsLive [(2, 4)] 2 3 ∧ ¬ IsLive [(2, 4)] 2 4 ∧
    IsLive [(2, 4)] 1 5 ∧ ¬ IsLive [(2, 4)] 3 1 := by
  norm_num [IsLive]

-- Both edges are live at time 3. Each target has density exp(-6), not 2 * exp(-6).
private theorem density_per_live_target :
    edgeDensity [(2, 4)] 1 3 = ENNReal.ofReal (Real.exp (-6)) ∧
    edgeDensity [(2, 4)] 2 3 = ENNReal.ofReal (Real.exp (-6)) := by
  norm_num [edgeDensity, IsLive, exposure]

private theorem density_support : edgeDensity [(2, 4)] 2 4 = 0 ∧
    edgeDensity [(2, 4)] 2 5 = 0 ∧ edgeDensity [(2, 4)] 3 1 = 0 ∧
    edgeDensity [(2, 4)] 1 (-1) = 0 ∧ edgeDensity [(2, 4)] 2 0 = 1 ∧
    edgeDensity [(2, 4)] 1 5 = ENNReal.ofReal (Real.exp (-9)) := by
  norm_num [edgeDensity, IsLive, exposure]

-- The point value drops at 4, even though a single endpoint does not affect the integral.
private theorem blockCount_at_cutoff : blockCount [(2, 4)] 3 = 2 ∧
    blockCount [(2, 4)] 4 = 1 ∧ blockCount [(2, 4)] 5 = 1 := by
  norm_num [blockCount, Set.indicator, Set.mem_Iio]

-- Rows for labels 2, 3, 4, in order of target label. Only these six coordinates are used.
private def threeRows : Clocks
  | (2, 1) => 4
  | (3, 1) => 7
  | (3, 2) => 3
  | (4, 1) => 8
  | (4, 2) => 6
  | (4, 3) => 5
  | _ => 0

-- Label 3 meets edge 2 at height 3. Its own edge must therefore end at 3, not 7:
-- at the next insertion both finite-edge clocks (6 and 5) ring after their edges end.
private theorem three_rows_retain_winning_height :
    attachment threeRows 0 = (1, 4) ∧
    attachment threeRows 1 = (2, 3) ∧
    olderEdges threeRows 2 = [(3, 3), (2, 4)] ∧
    attachment threeRows 2 = (1, 8) := by
  norm_num [threeRows, attachment, olderEdges, chooseEdge]

-- Only the permanent edge contributes beyond height 4, not both edges for all six units.
example : treeMeasure.real {ω | 6 ≤ (chooseEdge (fun j => ω (3, j)) [(2, 4)]).2} =
    Real.exp (-10) := by
  have h := attachment_survival [(2, 4)] 3 6 (by norm_num) (by simp) (by simp)
  norm_num [exposure] at h ⊢
  exact h

-- Clock rows constant across targets force attachment to edge 1. The first lengths
-- are 4, 9, 1, 2: after the maximum at label 3, label 5 is a record of GLOBAL rank 3.
private def height (j : ℕ) : ℝ :=
  if j = 2 then 4 else if j = 3 then 9 else if j = 5 then 2 else 1

private def sample : Clocks := fun ij => height ij.1

private theorem sample_length (n : ℕ) : (attachment sample n).2 = height (n + 2) := by
  unfold attachment
  rw [chooseEdge_permanent _ _ (fun _ _ => le_rfl)]
  rfl

private theorem sample_peaks :
    peakIndex (fun n => height (n + 2)) 0 = 1 ∧ peakIndex (fun n => height (n + 2)) 1 = 3 := by
  have h₁ : suffixPeak (fun n => height (n + 2)) 0 = 1 := by
    apply suffixPeak_eq_of_unique (by decide)
    intro j _ hj
    have h : j + 2 ≠ 3 := by omega
    simp [height, h]
    split_ifs <;> norm_num
  refine ⟨h₁, ?_⟩
  simp only [peakIndex, h₁]
  apply suffixPeak_eq_of_unique (by decide)
  intro j h₂ hj
  have ha : j + 2 ≠ 2 := by omega
  have hb : j + 2 ≠ 3 := by omega
  have hc : j + 2 ≠ 5 := by omega
  have hz : j ≠ 0 := by omega
  norm_num [height, hz, hb, hc]

theorem record_labels_and_ranks : (record 0 sample, record 1 sample) = ((1, 3), (3, 5)) := by
  simp only [record, sample_length, recordOf, sample_peaks.1, sample_peaks.2]
  have h : Finset.range 3 = {0, 1, 2} := by decide
  norm_num [h, height, Finset.filter_insert, Finset.filter_singleton]

-- From (1,4) the increment's survival at 2 is 1/3, and at 3 it is 1/21.
-- Its point mass at 2 is their difference, not either survival value.
public theorem rank_tail_distinguishes_mass :
    rankTail 1 4 1 = 1 ∧ rankTail 1 4 2 = 1 / 3 ∧ rankTail 1 4 3 = 1 / 21 ∧
    rankTail 1 4 4 = 0 ∧ rankTail 1 4 2 - rankTail 1 4 3 = 2 / 7 := by
  norm_num [rankTail, Nat.choose]

example : arrivalTail 4 3 1 = 1 ∧ arrivalTail 4 3 2 = 7 / 8 ∧
    arrivalTail 4 3 1 - arrivalTail 4 3 2 = 1 / 8 := by norm_num [arrivalTail]

-- Window 0, coordinate 0 uses records 1 and 2 (source indexing); advancing the
-- window by one must advance BOTH numerator records, not just the denominator.
private def path : ℕ → ℕ × ℕ := fun k => (2 * k + 1, 3 * k + 3)

example : rescale path 0 0 = (9 / 6, 3 / 6) ∧ rescale path 1 0 = (25 / 9, 6 / 9) := by
  norm_num [rescale, path]

example (u : (ℕ ⊕ ℕ) → ℝ) : limitPair 1 u =
    (((u (.inl 0) + u (.inl 1)) * u (.inr 0) + u (.inl 2)) * u (.inr 1), u (.inr 1)) := rfl

example (s : ℝ) : pairDensity (s, 0) = 0 ∧ pairDensity (s, 1) = 0 := by simp [pairDensity]
example : pairDensity (1, 1 / 2) = ENNReal.ofReal (4 * Real.exp (-2)) := by norm_num [pairDensity]

end DomainsTest.Biology.PopulationGenetics.Coalescent.ExternalRecords
