/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.DirectionalSelectionTest
import Batteries.Tactic.Lint
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Tests of the single-variant time-transect statistic -/

open Matrix
open scoped NNReal
open MathlibExt.Probability.Statistics.LinearModel.AverageInformation (precision)
open MathlibExt.Probability.FiniteProbability (sampleVar sampleMean_eq_sum_div)
open Domains.Biology.PopulationGenetics.LogitLinearMixedModel
open MathlibExt.Biology.StatisticalGenetics.Eigenstrat (alleleFreq)
open MathlibExt.Probability.Statistics.PCA (colMean)
open MathlibExt.Probability.Statistics.GeneralizedLeastSquares (glsMatrix)
open MathlibExt.Probability.Statistics.GeneralizedLeastSquaresBridge (glsEstimator)

namespace DomainsTest.Biology.PopulationGenetics.DirectionalSelectionTest

private theorem fiber (m : Fin 2) : (Finset.univ.filter (fun i : Fin 2 => id i = m)) = {m} := by
  ext i
  simp

/-- Two singleton clusters at dates −1 and 0. The tested marker and the third marker are on
chromosome 1, and the admissible reference marker is heterozygous in both individuals.

Sources: Test data constructed here for Akbari et al., Methods, Eqs. (1), (3)–(4). -/
private def transect : Transect 2 3 2 where
  genotype := !![0, 1, 0; 2, 1, 2]
  chromosome := ![1, 2, 1]
  cluster := id
  occupied m := by simp only [clusterSize, fiber, Finset.card_singleton, Nat.zero_lt_one]
  date := ![⟨-1, by norm_num⟩, ⟨0, le_rfl⟩]
  individualDate := ![⟨-1, by norm_num⟩, ⟨0, le_rfl⟩]

private theorem freq (j : Fin 3) : transect.sampleFrequency j = 1 / 2 := by
  fin_cases j <;>
    norm_num [Transect.sampleFrequency, alleleFreq, colMean, transect, Fin.sum_univ_two]

private theorem panel : transect.referenceMarkers 0 = {1} := by
  ext k
  simp only [Transect.referenceMarkers, Finset.mem_filter, Finset.mem_univ, true_and, freq,
    Finset.mem_singleton]
  fin_cases k <;> norm_num [transect]

private theorem count (j : Fin 3) (i : Fin 2) :
    transect.observedCount j i = (transect.genotype i j : ℕ) := by
  rw [Transect.observedCount, show transect.cluster = id from rfl, fiber, Finset.sum_singleton]

private theorem size (i : Fin 2) : clusterSize transect.cluster i = 1 := by
  rw [clusterSize, show transect.cluster = id from rfl, fiber, Finset.card_singleton]

private theorem weight (i : Fin 2) : transect.workingWeight 0 i = 1 / 2 := by
  norm_num [Transect.workingWeight, size]

private theorem response : transect.workingResponse 0 0 = ![-2, 2] := by
  funext i
  rw [Transect.workingResponse, count, weight, size]
  fin_cases i <;> norm_num [transect]

private theorem covariance (j : Fin 3) : transect.workingCovariance j 0 0 = !![2, 0; 0, 2] := by
  ext i k
  fin_cases i <;> fin_cases k <;> norm_num [Transect.workingCovariance, weight, Matrix.diagonal]

private theorem design : transect.timeDesign = !![1, -1; 1, 0] := by
  ext i k
  fin_cases i <;> fin_cases k <;> rfl

-- The first GLS step for the separated marker gives slope 4. Its updated second logit is 2,
-- not the supplied zero, so it cannot produce any fitted result (or a significance call).
example : transect.directionalSelectionTest 0 0 0 (fun _ => 0) = none := by
  have h : transect.workingLogitUpdate 0 0 0 1 = 2 := by
    norm_num [Transect.workingLogitUpdate, Transect.workingCoefficients, response, covariance,
      design, glsEstimator, glsMatrix, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.vecHead, Matrix.vecTail]
  have hn : ¬ transect.IsStationaryFit 0 0 0 (fun _ => 0) := by
    intro hf
    have he := congrFun hf.2.2.2.2.1 1
    rw [h] at he
    norm_num at he
  simp [Transect.directionalSelectionTest, hn]

private theorem panelOne : transect.referenceMarkers 1 = {0, 2} := by
  ext k
  simp only [Transect.referenceMarkers, Finset.mem_filter, Finset.mem_univ, true_and, freq,
    Finset.mem_insert, Finset.mem_singleton]
  fin_cases k <;> norm_num [transect]

-- Rewrite the entire panel-dependent construction at once, including the domain Fin s.card.
private theorem loco_on_panel {N M C : ℕ} (d : Transect N M C) (j : Fin M) (s : Finset (Fin M))
    (h : d.referenceMarkers j = s) : d.locoRelationship j = clusterRelationship d.cluster
      (genotypeRelationship (fun i (l : Fin s.card) =>
        ((d.genotype i (s.orderEmbOfFin rfl l) : ℕ) : ℝ))
        (fun l => d.sampleFrequency (s.orderEmbOfFin rfl l))) :=
  congrArg (fun t : Finset (Fin M) => clusterRelationship d.cluster (genotypeRelationship
    (fun i (l : Fin t.card) => ((d.genotype i (t.orderEmbOfFin rfl l) : ℕ) : ℝ))
    (fun l => d.sampleFrequency (t.orderEmbOfFin rfl l)))) h

private theorem kinshipOne : transect.locoRelationship 1 = !![2, -2; -2, 2] := by
  let s : Finset (Fin 3) := {0, 2}
  let e := s.orderEmbOfFin (k := 2) (by decide)
  have he : (![0, 2] : Fin 2 → Fin 3) = e := by
    apply Finset.orderEmbOfFin_unique
    · intro l
      fin_cases l <;> decide
    · intro a b hab
      fin_cases a <;> fin_cases b <;> norm_num at *
  ext i k
  rw [loco_on_panel transect 1 _ panelOne]
  change clusterRelationship id (genotypeRelationship
    (fun (i : Fin 2) (l : Fin 2) => ((transect.genotype i (e l) : ℕ) : ℝ))
    (fun l => transect.sampleFrequency (e l))) (id i) (id k) = _
  rw [clusterRelationship_apply_of_injective Function.injective_id]
  simp only [genotypeRelationship, Fin.sum_univ_two, freq, ← he]
  fin_cases i <;> fin_cases k <;> norm_num [transect]

-- Same counts, dates and logits: the LOCO off-diagonal doubles the drift contribution to the
-- variance of the difference. Discarding the off-diagonal would incorrectly give 8 instead of 12.
example : transect.slopeVariance 1 0 1 = 12 ∧ transect.slopeVariance 1 0 0 = 4 := by
  have hv : transect.workingCovariance 1 0 1 = !![4, -2; -2, 4] := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      norm_num [Transect.workingCovariance, weight, kinshipOne, Matrix.diagonal]
  norm_num [Transect.slopeVariance, hv, covariance, design, Matrix.inv_def,
    Matrix.adjugate_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two]

-- The heterozygous marker has an actual neutral fixed point, not just a zero working slope.
example : (transect.directionalSelectionTest 1 0 0 (fun _ => 0)).map VariantTest.z = some 0 := by
  have hu : transect.workingResponse 1 0 = 0 := by
    funext i
    rw [Transect.workingResponse, count, weight, size]
    fin_cases i <;> norm_num [transect]
  have hP : precision transect.timeDesign (transect.workingCovariance 1 0 0) = 0 := by
    rw [covariance, design]
    ext i k
    fin_cases i <;> fin_cases k <;> norm_num [precision, Matrix.inv_def, Matrix.adjugate_fin_two,
      Matrix.det_fin_two, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.vecHead, Matrix.vecTail]
  have hs : transect.IsStationaryFit 1 0 0 (fun _ => 0) := by
    simp only [Transect.IsStationaryFit, Transect.workingLogitUpdate, Transect.driftScore, hP, hu]
    norm_num [freq, panelOne, Transect.slopeVariance, covariance, design,
      Transect.workingCoefficients, hu, glsEstimator, Matrix.inv_def, Matrix.adjugate_fin_two,
      Matrix.det_fin_two, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.vecHead, Matrix.vecTail]
  simp [Transect.directionalSelectionTest, hs, VariantTest.z, Transect.workingCoefficients,
    glsEstimator, hu]

/-- Three singleton clusters. The first two have the same date but opposite reference-marker
dosages; their contrast remains after fitting the two fixed effects.

Sources: Synthetic test of Akbari et al., Methods, Eqs. (1), (3)–(4), and the drift floor. -/
private def residualContrast : Transect 3 2 3 where
  genotype := !![1, 0; 1, 2; 1, 1]
  chromosome := ![1, 2]
  cluster := id
  occupied i := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  date := ![⟨-1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨0, le_rfl⟩]
  individualDate := ![⟨-1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨0, le_rfl⟩]

-- The logits are already fixed, but the REML drift score is −1/3. At τ=1 this is not a fit
-- for floor 0; it *is* stationary for floor 1. Testing only the logits or only feasibility
-- would accept both, and requiring a zero score at the boundary would reject both.
example : residualContrast.directionalSelectionTest 0 0 1 (fun _ => 0) = none ∧
    (residualContrast.directionalSelectionTest 0 0 1 (fun _ => 1)).isSome := by
  let d := residualContrast
  have hf (j : Fin 2) : d.sampleFrequency j = 1 / 2 := by
    fin_cases j <;> norm_num [Transect.sampleFrequency, alleleFreq, colMean, d, residualContrast,
      Fin.sum_univ_three]
  have hpanel : d.referenceMarkers 0 = {1} := by
    ext k
    simp only [Transect.referenceMarkers, Finset.mem_filter, Finset.mem_univ, true_and, hf,
      Finset.mem_singleton]
    fin_cases k <;> norm_num [d, residualContrast]
  have hK : d.locoRelationship 0 = !![2, -2, 0; -2, 2, 0; 0, 0, 0] := by
    ext i k
    rw [loco_on_panel d 0 _ hpanel]
    change clusterRelationship id (genotypeRelationship
      (fun (a : Fin 3) (l : Fin 1) => ((d.genotype a
        (({1} : Finset (Fin 2)).orderEmbOfFin (by decide) l) : ℕ) : ℝ))
      (fun l => d.sampleFrequency (({1} : Finset (Fin 2)).orderEmbOfFin (by decide) l)))
      (id i) (id k) = _
    rw [clusterRelationship_apply_of_injective Function.injective_id]
    simp only [genotypeRelationship, Finset.orderEmbOfFin_singleton, hf, Fin.sum_univ_one]
    fin_cases i <;> fin_cases k <;> norm_num [d, residualContrast]
  have hn (i : Fin 3) : clusterSize d.cluster i = 1 := by fin_cases i <;> decide
  have hy (i : Fin 3) : d.observedCount 0 i = 1 := by fin_cases i <;> decide
  have hu : d.workingResponse 0 0 = 0 := by
    funext i
    norm_num [Transect.workingResponse, hn, hy]
  have hX : d.timeDesign = !![1, -1; 1, -1; 1, 0] := by
    ext i k
    fin_cases i <;> fin_cases k <;> rfl
  have hV : d.workingCovariance 0 0 1 = !![4, -2, 0; -2, 4, 0; 0, 0, 2] := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      norm_num [Transect.workingCovariance, Transect.workingWeight, hK, hn, Matrix.diagonal]
  have hW : (d.workingCovariance 0 0 1)⁻¹ =
      !![1/3, 1/6, 0; 1/6, 1/3, 0; 0, 0, 1/2] := by
    apply Matrix.inv_eq_right_inv
    rw [hV]
    ext i k
    fin_cases i <;> fin_cases k <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three, one_apply]
  have hP : precision d.timeDesign (d.workingCovariance 0 0 1) =
      !![1/12, -(1/12), 0; -(1/12), 1/12, 0; 0, 0, 0] := by
    rw [precision, hW, hX]
    ext i k
    fin_cases i <;> fin_cases k <;> norm_num [Matrix.inv_def, Matrix.adjugate_fin_two,
      Matrix.det_fin_two, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
  have hs : d.driftScore 0 0 1 = -(1/3) := by
    norm_num [Transect.driftScore, hu, hP, hK, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
  have hi : d.workingLogitUpdate 0 0 1 = 0 := by
    simp [Transect.workingLogitUpdate, Transect.workingCoefficients, glsEstimator, hu]
  have ht : d.date 0 ≠ d.date 2 := by
    intro h
    have e := congrArg Subtype.val h
    change (-1 : ℝ) = 0 at e
    norm_num at e
  have hv := d.slopeVariance_pos ht 0 0 1
  change 0 < d.slopeVariance 0 0 1 at hv
  change d.directionalSelectionTest _ _ _ _ = none ∧ _
  constructor
  · have hnfit : ¬ d.IsStationaryFit 0 0 1 (fun _ => 0) := by
      norm_num [Transect.IsStationaryFit, hf, hpanel, hi, hv, hs]
    simp [Transect.directionalSelectionTest, hnfit]
  · apply (d.test_isSome_iff 0 0 1 (fun _ => 1)).mpr
    norm_num [Transect.IsStationaryFit, hf, hpanel, hi, hv, hs]

/-- Two diploid individuals per date, with one and three allele copies at the tested marker,
respectively. The reference marker is polymorphic but has zero centered dosage in every sample.

Sources: Synthetic nonseparated example for Akbari et al., Methods, Eqs. (1), (3)–(4). -/
private noncomputable def interior : Transect 4 2 2 where
  genotype := !![0, 1; 1, 1; 1, 1; 2, 1]
  chromosome := ![1, 2]
  cluster := ![0, 0, 1, 1]
  occupied m := by fin_cases m <;> decide
  date := transect.date
  individualDate := ![⟨-(3 / 2), by norm_num⟩, ⟨-(1 / 2), by norm_num⟩, ⟨0, le_rfl⟩, ⟨0, le_rfl⟩]

-- This is a fitted, nonzero score, not a first iterate. At zero drift the two fitted frequencies
-- equal the empirical frequencies 1/4 and 3/4. The working residuals vanish, and the GLS update
-- reproduces the logits at both dates. Its slope is 2 log 3 with standard error √(8/3).
example : (interior.directionalSelectionTest 0 ![-Real.log 3, Real.log 3] 0 (fun _ => 0)).map
    VariantTest.z = some (2 * Real.log 3 / √(8 / 3)) := by
  let η : Fin 2 → ℝ := ![-Real.log 3, Real.log 3]
  have hf (j : Fin 2) : interior.sampleFrequency j = 1 / 2 := by
    fin_cases j <;> norm_num [Transect.sampleFrequency, alleleFreq, colMean, interior,
      Fin.sum_univ_four]
  have hp : (interior.referenceMarkers 0).Nonempty := ⟨1, by
    simp only [Transect.referenceMarkers, Finset.mem_filter, Finset.mem_univ, true_and, hf]
    norm_num [interior]⟩
  have hn (i : Fin 2) : clusterSize interior.cluster i = 2 := by fin_cases i <;> decide
  have hy (i : Fin 2) : interior.observedCount 0 i = (![1, 3] : Fin 2 → ℕ) i := by
    fin_cases i <;> decide
  have hs : Real.sigmoid (Real.log 3) = 3 / 4 := by
    rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hw (i : Fin 2) : interior.workingWeight η i = 3 / 4 := by
    rw [Transect.workingWeight, hn]
    fin_cases i <;> norm_num [η, Real.sigmoid_neg, hs]
  have hu : interior.workingResponse 0 η = η := by
    funext i
    rw [Transect.workingResponse, hy, hn, hw]
    fin_cases i <;> norm_num [η, Real.sigmoid_neg, hs]
  have hV : interior.workingCovariance 0 η 0 = !![4 / 3, 0; 0, 4 / 3] := by
    ext i k
    fin_cases i <;> fin_cases k <;> norm_num [Transect.workingCovariance, hw, Matrix.diagonal]
  have hX : interior.timeDesign = !![1, -1; 1, 0] := design
  have hP : precision interior.timeDesign (interior.workingCovariance 0 η 0) = 0 := by
    rw [hX, hV]
    ext i k
    fin_cases i <;> fin_cases k <;> norm_num [precision, Matrix.inv_def, Matrix.adjugate_fin_two,
      Matrix.det_fin_two, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.vecHead, Matrix.vecTail]
  have hb : interior.workingCoefficients 0 η 0 = ![Real.log 3, 2 * Real.log 3] := by
    rw [Transect.workingCoefficients, hX, hV, hu]
    funext i
    fin_cases i <;> norm_num [η, glsEstimator, glsMatrix, Matrix.inv_def, Matrix.adjugate_fin_two,
      Matrix.det_fin_two, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    ring
  have hv : interior.slopeVariance 0 η 0 = 8 / 3 := by
    rw [Transect.slopeVariance, hX, hV]
    norm_num [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two]
  have hfix : interior.workingLogitUpdate 0 η 0 = η := by
    simp only [Transect.workingLogitUpdate, hb, hX, NNReal.coe_zero, zero_smul, zero_mulVec,
      add_zero]
    funext i
    fin_cases i <;> norm_num [η, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hscore : interior.driftScore 0 η 0 = 0 := by simp [Transect.driftScore, hP]
  have hc : interior.IsStationaryFit 0 η 0 (fun _ => 0) := by
    norm_num [Transect.IsStationaryFit, hf, hp, hv, hfix, hscore]
  change (interior.directionalSelectionTest 0 η 0 (fun _ => 0)).map _ = _
  simp [Transect.directionalSelectionTest, hc, VariantTest.z, hb, hv]

-- Individuals at −3/2, −1/2, 0, 0 have variance 3/8. Repeating their cluster means −1, 0
-- would give 1/4 instead. Both the slope and the drift below come from the unclustered fit.
example (r : VariantTest interior.unclustered 0 (fun _ => 0)) :
    interior.individualTrendShare r = varianceShare
      (interior.unclustered.workingCoefficients 0 r.logits r.drift 1) (3 / 8) r.drift := by
  have h : sampleVar (fun i => (interior.individualDate i : ℝ)) = 3 / 8 := by
    norm_num [sampleVar, sampleMean_eq_sum_div, interior, Fin.sum_univ_four]
  rw [Transect.individualTrendShare, h]

-- Dropping below the MAF-specific floor must not silently produce a zero score.
example : transect.directionalSelectionTest 0 0 0 (fun _ => 1) = none := by
  have hn : ¬ transect.IsStationaryFit 0 0 0 (fun _ => 1) := fun h =>
    (by norm_num : ¬ (1 : ℝ≥0) ≤ 0) h.2.2.1
  simp [Transect.directionalSelectionTest, hn]

-- Both tails contribute, the boundary is included in the enrichment curve, and its baseline
-- is the whole panel. At the higher cutoff the tail is empty, not evidence of zero enrichment.
example : gwasTailEnrichment (Finset.univ : Finset (Fin 2)) ![-3, 1] (fun _ => 1 / 4)
    ![true, false] 0 0 3 = some 2 := by
  norm_num [gwasTailEnrichment, Finset.univ_fin2, Finset.filter_singleton, Finset.filter_insert]

example : gwasTailEnrichment (Finset.univ : Finset (Fin 2)) ![-3, 1] (fun _ => 1 / 4)
    ![true, false] 0 0 4 = none := by
  norm_num [gwasTailEnrichment, Finset.univ_fin2, Finset.filter_singleton, Finset.filter_insert]

example : gwasTailEnrichment (Finset.univ : Finset (Fin 2)) ![-3, 1] (fun _ => 1 / 4)
    (fun _ => false) 0 0 0 = none := by
  simp [gwasTailEnrichment]

-- With two hits, unequal MAF-adjusted expectations still give nontrivial enrichment.
-- The selected hit has baseline probability 3/4, the other 1/2: (4/3) / ((2+4/3)/2) = 4/5.
example : gwasTailEnrichment (Finset.univ : Finset (Fin 2)) ![1, -3] ![1 / 4, 1 / 2]
    (fun _ => true) (-Real.log 3) (4 * Real.log 3) 3 = some (4 / 5) := by
  have h₀ : -Real.log 3 + 4 * Real.log 3 * (1 / 4) = 0 := by ring
  have h₁ : -Real.log 3 + 4 * Real.log 3 * (1 / 2) = Real.log 3 := by ring
  have hs : Real.sigmoid (Real.log 3) = 3 / 4 := by
    rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  norm_num [gwasTailEnrichment, Finset.univ_fin2, Finset.filter_singleton, Finset.filter_insert,
    h₀, h₁, hs]

example : exceedsStudyCutoff (-8.23) := by norm_num [exceedsStudyCutoff]

example : ¬ exceedsStudyCutoff 8.2295 := by norm_num [exceedsStudyCutoff]

section FlatDrift

/-- Consecutive blocks of 64 diploid individuals form the four clusters.

Sources: Synthetic regression for Akbari et al., Methods, Eqs. (1), (3)–(4). -/
private def groupOf (i : Fin 256) : Fin 4 := ⟨i.val / 64, by omega⟩

/-- The single reference marker has dosage zero in the first two groups and two in the last two.

Sources: Synthetic regression for Akbari et al., Methods, Eq. (4). -/
private def refCall (m : Fin 4) : Fin 3 := if m.val < 2 then 0 else 2

/-- The centered reference dosage `v = (−1,−1,1,1)`, collinear with intercept and date.

Sources: Synthetic regression for Akbari et al., Methods, Eqs. (1), (3)–(4). -/
private def v (m : Fin 4) : ℝ := ((refCall m : ℕ) : ℝ) - 1

/-- Four clusters at dates `(−1,−1,0,0)` with tested counts `(32,32,96,96)` out of 128 each.
The two markers are on distinct chromosomes, and each has pooled allele frequency one half.

Sources: Synthetic regression for Akbari et al., Methods, Eqs. (1), (3)–(4). -/
private def flat : Transect 256 2 4 where
  genotype i j := if j = 0 then
    if (groupOf i).val < 2 then (if i.val % 64 < 32 then 1 else 0)
    else (if i.val % 64 < 32 then 2 else 1)
    else refCall (groupOf i)
  chromosome := ![1, 2]
  cluster := groupOf
  occupied m := by fin_cases m <;> decide +kernel
  date := ![⟨-1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨0, le_rfl⟩, ⟨0, le_rfl⟩]
  individualDate i := if (groupOf i).val < 2 then ⟨-1, by norm_num⟩ else ⟨0, le_rfl⟩

private theorem flatSize (m : Fin 4) : clusterSize flat.cluster m = 64 := by
  fin_cases m <;> decide +kernel

private theorem flatCount (m : Fin 4) :
    flat.observedCount 0 m = (![32, 32, 96, 96] : Fin 4 → ℕ) m := by
  fin_cases m <;> decide +kernel

private theorem flatFreq (j : Fin 2) : flat.sampleFrequency j = 1 / 2 := by
  have h : ∑ i : Fin 256, (flat.genotype i j : ℕ) = 256 := by fin_cases j <;> decide +kernel
  unfold Transect.sampleFrequency alleleFreq colMean
  rw [← Nat.cast_sum, h]
  norm_num

private theorem flatPanel : flat.referenceMarkers 0 = {1} := by
  ext k
  simp only [Transect.referenceMarkers, Finset.mem_filter, Finset.mem_univ, true_and, flatFreq,
    Finset.mem_singleton]
  fin_cases k <;> norm_num [flat]

private theorem flatK : flat.locoRelationship 0 = fun m n => 2 * v m * v n := by
  rw [loco_on_panel flat 0 _ flatPanel]
  trans clusterRelationship flat.cluster (fun i k => 2 * v (flat.cluster i) * v (flat.cluster k))
  · apply congrArg (clusterRelationship flat.cluster)
    ext i k
    change genotypeRelationship (fun (a : Fin 256) (l : Fin 1) =>
      ((flat.genotype a (({1} : Finset (Fin 2)).orderEmbOfFin (by decide) l) : ℕ) : ℝ))
      (fun l => flat.sampleFrequency (({1} : Finset (Fin 2)).orderEmbOfFin (by decide) l)) i k = _
    have href (a : Fin 256) : flat.genotype a 1 = refCall (flat.cluster a) := rfl
    simp only [genotypeRelationship, Finset.orderEmbOfFin_singleton, flatFreq, Fin.sum_univ_one,
      href, v]
    ring
  · ext m n
    let s (a : Fin 4) := Finset.univ.filter fun i => flat.cluster i = a
    have hsum : (∑ i ∈ s m, ∑ k ∈ s n, 2 * v (flat.cluster i) * v (flat.cluster k)) =
        ∑ _i ∈ s m, ∑ _k ∈ s n, 2 * v m * v n := by
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hk).2]
    change 1 / ((clusterSize flat.cluster m : ℝ) * clusterSize flat.cluster n) *
      (∑ i ∈ s m, ∑ k ∈ s n, 2 * v (flat.cluster i) * v (flat.cluster k)) = _
    rw [hsum]
    simp only [Finset.sum_const, nsmul_eq_mul]
    change 1 / ((clusterSize flat.cluster m : ℝ) * clusterSize flat.cluster n) *
      ((clusterSize flat.cluster m : ℝ) * ((clusterSize flat.cluster n : ℝ) * _)) = _
    rw [flatSize, flatSize]
    ring

private theorem flatDesign : flat.timeDesign = !![1, -1; 1, -1; 1, 0; 1, 0] := by
  ext i k
  fin_cases i <;> fin_cases k <;> rfl

private theorem flatGramUnit (η : Fin 4 → ℝ) (τ : ℝ≥0) :
    IsUnit (flat.timeDesignᵀ * (flat.workingCovariance 0 η τ)⁻¹ * flat.timeDesign) := by
  have ht : flat.date 0 ≠ flat.date 2 := by
    intro he
    have h := congrArg Subtype.val he
    change (-1 : ℝ) = 0 at h
    norm_num at h
  have hv := flat.slopeVariance_pos ht 0 η τ
  by_contra hn
  rw [Matrix.nonsing_inv_apply_not_isUnit _ (mt (Matrix.isUnit_iff_isUnit_det _).mpr hn)] at hv
  exact (lt_irrefl (0 : ℝ)) hv

-- This is not a zero GRM: its columns lie in the span of (intercept, date), so PK = 0 for
-- every working covariance in this experiment, not just at one numerically chosen iterate.
private theorem flatPK (η : Fin 4 → ℝ) (τ : ℝ≥0) :
    precision flat.timeDesign (flat.workingCovariance 0 η τ) * flat.locoRelationship 0 = 0 := by
  let X := flat.timeDesign
  let V := flat.workingCovariance 0 η τ
  let B : Matrix (Fin 2) (Fin 4) ℝ := fun i n => (![2, 4] : Fin 2 → ℝ) i * v n
  have hK : flat.locoRelationship 0 = X * B := by
    rw [flatK]
    ext i k
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases k <;> norm_num [X, flatDesign, B, v, refCall]
  have hform : precision X V = V⁻¹ - (V⁻¹ * X) * glsMatrix X V := by
    simp only [precision, glsMatrix, Matrix.mul_assoc]
  have hPX : precision X V * X = 0 := by
    rw [hform, Matrix.sub_mul, Matrix.mul_assoc (V⁻¹ * X),
      MathlibExt.Probability.Statistics.GeneralizedLeastSquares.glsMatrix_mul_self
        (flatGramUnit η τ), Matrix.mul_one, sub_self]
  change precision X V * _ = _
  rw [hK, ← Matrix.mul_assoc, hPX, Matrix.zero_mul]

-- The floor still returns a fitted score; the previously admissible positive drift returns none.
example : let η := ![-Real.log 3, -Real.log 3, Real.log 3, Real.log 3]
    (flat.directionalSelectionTest 0 η 0 (fun _ => 0)).map VariantTest.z =
      some (2 * Real.log 3 / √(1 / 24)) ∧
    flat.directionalSelectionTest 0 η 1 (fun _ => 0) = none := by
  dsimp only
  let η := ![-Real.log 3, -Real.log 3, Real.log 3, Real.log 3]
  let b := ![Real.log 3, 2 * Real.log 3]
  have hs : Real.sigmoid (Real.log 3) = 3 / 4 := by
    rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hw (i : Fin 4) : flat.workingWeight η i = 24 := by
    rw [Transect.workingWeight, flatSize]
    fin_cases i <;> norm_num [η, Real.sigmoid_neg, hs]
  have hu : flat.workingResponse 0 η = η := by
    funext i
    rw [Transect.workingResponse, flatCount, flatSize, hw]
    fin_cases i <;> norm_num [η, Real.sigmoid_neg, hs]
  have hx : flat.timeDesign *ᵥ b = η := by
    rw [flatDesign]
    funext i
    fin_cases i <;> norm_num [b, η, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hb : flat.workingCoefficients 0 η 0 = b := by
    unfold Transect.workingCoefficients glsEstimator
    rw [hu]
    calc _ = glsMatrix flat.timeDesign (flat.workingCovariance 0 η 0) *ᵥ (flat.timeDesign *ᵥ b) :=
          congrArg _ hx.symm
      _ = b := by rw [Matrix.mulVec_mulVec,
                    MathlibExt.Probability.Statistics.GeneralizedLeastSquares.glsMatrix_mul_self
                      (flatGramUnit η 0), Matrix.one_mulVec]
  have hfix : flat.workingLogitUpdate 0 η 0 = η := by
    simp [Transect.workingLogitUpdate, hb, hx]
  have hW : (flat.workingCovariance 0 η 0)⁻¹ = diagonal (fun _ => 24) := by
    apply Matrix.inv_eq_right_inv
    simp [Transect.workingCovariance, hw, Matrix.diagonal_mul_diagonal]
  have hvar : flat.slopeVariance 0 η 0 = 1 / 24 := by
    rw [Transect.slopeVariance, hW, flatDesign]
    norm_num [Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Matrix.diagonal, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.vecHead, Matrix.vecTail]
  have hscore : flat.driftScore 0 η 0 = 0 := by simp [Transect.driftScore, flatPK]
  have hfit : flat.IsStationaryFit 0 η 0 (fun _ => 0) := by
    norm_num [Transect.IsStationaryFit, flatFreq, flatPanel, hvar, hfix, hscore]
  have hnot : ¬ flat.IsStationaryFit 0 η 1 (fun _ => 0) := by
    intro h
    have impossible := h.drift_eq_floor_of_flat (flatPK η 1)
    norm_num at impossible
  change (flat.directionalSelectionTest 0 η 0 _).map _ = _ ∧
    flat.directionalSelectionTest 0 η 1 _ = none
  simp [Transect.directionalSelectionTest, hfit, hnot, VariantTest.z, hb, hvar, b]

-- The score actually returned at the floor crosses the source’s scalar cutoff.
example : exceedsStudyCutoff (2 * Real.log 3 / √(1 / 24)) := by
  have hlog : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  have hs : √(1 / 24 : ℝ) < 0.21 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp : 0 < Real.log 3 := by linarith
  rw [exceedsStudyCutoff, abs_of_pos (by positivity), lt_div_iff₀ (by norm_num),
    lt_div_iff₀ (by positivity)]
  linarith

end FlatDrift

#lint only unusedArguments in Domains.Biology.PopulationGenetics.DirectionalSelectionTest

end DomainsTest.Biology.PopulationGenetics.DirectionalSelectionTest
