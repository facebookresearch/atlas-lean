/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.SpikeSortingSelection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for robust spike detection and temperature-path cluster selection

* The signal `(0.6745, 0.6745, 10)` has noise level `1` and threshold `5`; a spike is detected at
  its third sample with positive polarity, but not with negative polarity.
* One Haar level maps `(1, 3)` to `(2√2, -√2)`; the four-level transform of a constant waveform
  `1` has first coefficient `4`.
* The Lilliefors statistic lies in `[0, 1]`, and keeping all `64` coefficients qualifies.
* On a path of two temperatures, where one cluster of four spikes splits into clusters of three and
  one spikes, the new cluster has increment `1` and the largest increment is `1`; with
  `N_inc = 1` both clusters at the higher temperature are selected; the border ratio is `1`, so no
  partition is discarded at `Thr_border = 0.4` and the higher temperature is discarded at
  `Thr_border = 2`; the cluster of three overlaps the cluster of four with coefficient `1`, so at
  `k_O = 0.9` the cluster of four is not kept while the cluster of one is.
* A cluster of one spike has total variance `0`, so every waveform is noise against it alone.
-/

open Finset Domains.Biology.Neuroscience.SpikeSortingSelection

/-- The signal `(0.6745, 0.6745, 10)`. -/
private noncomputable def x₀ : Fin 3 → ℝ := ![0.6745, 0.6745, 10]

private lemma x₀_noiseLevel : noiseLevel x₀ (by norm_num) = 1 := by
  have hu : (univ : Finset (Fin 3)).val = 0 ::ₘ 1 ::ₘ {2} := by decide
  simp only [noiseLevel, hu, Multiset.map_cons, Multiset.map_singleton]
  norm_num [x₀, Multiset.midpointMedian_eq_sorted, Multiset.sort_cons]

/-- The signal `(0.6745, 0.6745, 10)` has noise level `1`, the median of `|x| / 0.6745`. -/
example : noiseLevel x₀ (by norm_num) = 1 := x₀_noiseLevel

/-- Its detection threshold is `5`. -/
example : detectionThreshold x₀ (by norm_num) = 5 := by
  rw [detectionThreshold, x₀_noiseLevel]
  norm_num

/-- A spike is detected at the third sample with positive polarity. -/
example : IsDetection .positive x₀ (by norm_num) 2 := by
  refine ⟨1, rfl, ?_, ?_⟩ <;> simp only [detectionThreshold, x₀_noiseLevel] <;> norm_num [x₀]

/-- No spike is detected there with negative polarity. -/
example : ¬IsDetection .negative x₀ (by norm_num) 2 := by
  rintro ⟨j, hj, -, h⟩
  simp only [detectionThreshold, x₀_noiseLevel] at h
  norm_num [x₀] at h

/-- One Haar level maps `(1, 3)` to the approximation `2√2` and the detail `-√2`. -/
example : (haarStep (m := 1) ![1, 3]).1 0 = 2 * √2 ∧ (haarStep (m := 1) ![1, 3]).2 0 = -√2 := by
  have h : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < √2 := by positivity
  constructor
  · simp only [haarStep]
    field_simp
    norm_num
  · simp only [haarStep]
    field_simp
    norm_num

/-- The four-level transform of the constant waveform `1` has first coefficient `4`. -/
example : haarCoefficients (fun _ => 1) 0 = 4 := by
  have h : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < √2 := by positivity
  have h2 : (2 : ℝ) / √2 = √2 := by
    field_simp
    exact h.symm
  have h3 : (√2 + √2) / √2 = 2 := by
    field_simp
    ring
  simp [haarCoefficients, haarStep, Fin.append, Fin.addCases]
  rw [one_add_one_eq_two, h2, h3]
  field_simp
  nlinarith [h]

/-- The Lilliefors statistic lies in `[0, 1]`. -/
example {ι : Type*} (S : Finset ι) (c : ι → ℝ) (hS : 2 ≤ S.card) :
    0 ≤ lillieforsStatistic S c hS ∧ lillieforsStatistic S c hS ≤ 1 := by
  constructor
  · exact Real.iSup_nonneg fun t => abs_nonneg _
  · have key : ∀ a b : ℕ, a ≤ b → ∀ g : ℝ, 0 ≤ g → g ≤ 1 → |(a : ℝ) / b - g| ≤ 1 := by
      intro a b hab g hg0 hg1
      have h0 : (0 : ℝ) ≤ (a : ℝ) / b := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h1 : (a : ℝ) / b ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hab) (Nat.cast_nonneg _)
      rw [abs_sub_le_iff]
      constructor <;> linarith
    unfold lillieforsStatistic
    exact Real.iSup_le (fun t => key _ _ (card_filter_le _ _) _
      (ProbabilityTheory.cdf_nonneg _ _) (ProbabilityTheory.cdf_le_one _ _)) zero_le_one

/-- Keeping all `64` coefficients qualifies. -/
example {ι : Type*} (wave : ι → Fin 64 → ℝ) (S : Finset ι) (hS : 2 ≤ S.card) :
    IsSelectedCoefficientSet wave S hS 64 univ :=
  ⟨by simp, fun _ _ j hj => absurd (mem_univ j) hj⟩

/-- A cluster of one spike has total variance `0`. -/
example {ι : Type*} (wave : ι → EuclideanSpace ℝ (Fin 64)) (s : ι) :
    totalVariance wave {s} (singleton_nonempty s) = 0 := by
  simp [totalVariance, Cslib.MachineLearning.KMeans.centroid]

/-- Against a single cluster of one spike, every waveform is noise. -/
example {ι : Type*} (wave : ι → EuclideanSpace ℝ (Fin 64)) (s : ι) (w : EuclideanSpace ℝ (Fin 64)) :
    IsNoise wave {{s}} (by simp) w := by
  intro K hK ⟨_, h⟩
  rw [mem_singleton] at hK
  subst hK
  simp [totalVariance, Cslib.MachineLearning.KMeans.centroid] at h
  exact absurd h (not_lt.mpr dist_nonneg)

/-- A path of two temperatures: four spikes in one cluster at `T₀`, split into clusters of three
and one spikes at `T₁`. -/
private def path₀ : TemperaturePath (Fin 4) where
  m := 1
  cluster n i :=
    if n = 0 then (if i = 1 then univ else ∅)
    else if i = 1 then {0, 1, 2} else if i = 2 then {3} else ∅
  cluster_zero n := by simp
  disjoint n hn i j hij := by
    split_ifs <;> simp_all
  cover n hn s := by
    by_cases h0 : n = 0
    · exact ⟨1, by simp [h0]⟩
    · fin_cases s
      · exact ⟨1, by simp [h0]⟩
      · exact ⟨1, by simp [h0]⟩
      · exact ⟨1, by simp [h0]⟩
      · exact ⟨2, by simp [h0]⟩
  card_antitone n hn i j hi hij := by
    split_ifs <;> first | omega | simp

private lemma path₀_cluster_one_one : path₀.cluster 1 1 = {0, 1, 2} := by simp [path₀]
private lemma path₀_cluster_one_two : path₀.cluster 1 2 = {3} := by simp [path₀]
private lemma path₀_cluster_zero_one : path₀.cluster 0 1 = univ := by simp [path₀]

/-- The new cluster at `T₁` has increment `1`. -/
example : sizeIncrement path₀ 1 2 = 1 := by
  simp [sizeIncrement, path₀]

/-- The largest cluster at `T₁` has increment `-1`. -/
example : sizeIncrement path₀ 1 1 = -1 := by
  simp [sizeIncrement, path₀]

private lemma path₀_selected (j : ℕ) (hj : 1 ≤ j) (hj2 : j ≤ 2) : IsPeakSelected path₀ 1 1 j :=
  ⟨le_rfl, hj, 2, hj2, by simp [path₀], by simp [sizeIncrement, path₀]⟩

/-- With `N_inc = 1` both clusters at `T₁` are selected. -/
example : IsPeakSelected path₀ 1 1 1 ∧ IsPeakSelected path₀ 1 1 2 :=
  ⟨path₀_selected 1 le_rfl (by norm_num), path₀_selected 2 (by norm_num) le_rfl⟩

private lemma path₀_largestIncrement : largestIncrement path₀ 1 = 1 := by
  decide

/-- The largest increment at `T₁` is `1`. -/
example : largestIncrement path₀ 1 = 1 := path₀_largestIncrement

private lemma path₀_ratio :
    (((path₀.cluster 1 1).card : ℝ) + largestIncrement path₀ 1) / (path₀.cluster (1 - 1) 1).card =
      1 := by
  rw [path₀_largestIncrement, path₀_cluster_one_one, Nat.sub_self, path₀_cluster_zero_one]
  norm_num

private lemma path₀_border_low : regimeBorder path₀ ⟨0⟩ 0.4 = ⊤ := by
  rw [regimeBorder, Finset.min_eq_top, Finset.filter_eq_empty_iff]
  intro i hi
  have hi1 : i = 1 := by simp [path₀] at hi; omega
  subst hi1
  rw [path₀_ratio]
  norm_num

/-- At `Thr_border = 0.4` no partition is discarded. -/
example : regimeBorder path₀ ⟨0⟩ 0.4 = ⊤ := path₀_border_low

/-- At `Thr_border = 2` the partition at `T₁` is discarded. -/
example : regimeBorder path₀ ⟨0⟩ 2 = 1 := by
  have h : (Icc 1 path₀.m).filter (fun i => (((path₀.cluster i 1).card : ℝ) +
      largestIncrement path₀ i) / (path₀.cluster (i - 1) 1).card < 2) = {1} := by
    ext i
    simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩
      simp [path₀] at h2
      omega
    · rintro rfl
      refine ⟨⟨le_rfl, by simp [path₀]⟩, ?_⟩
      rw [path₀_ratio]
      norm_num
  rw [regimeBorder, h, Finset.min_singleton]
  rfl

private lemma path₀_overlap :
    overlapCoefficient (univ : Finset (Fin 4)) {0, 1, 2} (by simp) (by simp) = 1 := by
  simp [overlapCoefficient]

/-- The cluster of three spikes overlaps the cluster of four with coefficient `1`. -/
example : overlapCoefficient (univ : Finset (Fin 4)) {0, 1, 2} (by simp) (by simp) = 1 :=
  path₀_overlap

/-- At `k_O = 0.9` the cluster of one spike at `T₁` is kept. -/
example : IsKeptCluster path₀ ⟨0⟩ 1 0.4 0.9 1 2 := by
  refine ⟨path₀_selected 2 (by norm_num) le_rfl, by simp [path₀_border_low], ?_⟩
  rintro ⟨n', j', hsel, -, hlt, -⟩
  have := hsel.1
  simp [path₀] at this
  omega

/-- At `k_O = 0.9` the cluster of four spikes at `T₀` is not kept. -/
example : ¬IsKeptCluster path₀ ⟨0⟩ 1 0.4 0.9 0 1 := by
  rintro ⟨-, -, h⟩
  refine h ⟨1, 1, path₀_selected 1 le_rfl (by norm_num), by simp [path₀_border_low], by norm_num,
    by simp [path₀], by simp [path₀], ?_⟩
  simp only [path₀_cluster_zero_one, path₀_cluster_one_one, path₀_overlap]
  norm_num
