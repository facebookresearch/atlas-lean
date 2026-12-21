/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.LogNormalDispersionShrinkageEmpiricalBayes

/-!
# Tests for the log-normal empirical-Bayes dispersion procedure

Concrete values of the negative binomial mass in mean and dispersion coordinates, of the floor of
the prior variance estimate, of the Wald statistic and of the local false discovery rate; an
empirical quantile predicate that holds at a median and fails below it. Every nonempty list of
values has an empirical `p`-quantile, so a quantile routine meeting the theorem's hypothesis `hQ`
exists. With it the theorem applies on the space of pseudo-datasets, carrying their own law and
the identity map, and gives the count law with exposure `2`, Gamma mean `3` and dispersion `1/4`
mean `6` and variance `15`, and the Gamma law mean `3` and squared coefficient of variation
`1/4`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace DomainsTest.Biology.Omics.LogNormalDispersionShrinkageEmpiricalBayes

open Domains.Biology.Omics.LogNormalDispersionShrinkage
open WantedExt.Biology.LogNormalDispersionShrinkageWanted

/-! ### Definitions -/

/-- Mean `1`, dispersion `1`: `P(Y = 1) = Γ(2) / (Γ(1) 1!) · (1/2) · (1/2) = 1/4`. -/
example : countMass 1 1 1 = 1 / 4 := by
  norm_num [countMass]

/-- With the simulated noise above the robust variance the estimate is the floor `0.01`. -/
example (z : Fin 3 → ℝ) : (priorVarianceEstimate (fun _ _ _ => 0) z 1 : ℝ) = 0.01 := by
  norm_num [priorVarianceEstimate, robustVariance]

/-- Two groups of two unit-factor counts with means `2` and `6` and dispersion `1/4`:
`t = (2 - 6) / √((2 + 1) / 2 + (6 + 9) / 2) = -4/3`. -/
example : twoGroupWald ![1, 3, 5, 7] (![0, 0, 1, 1] : Fin 4 → Fin 2) (1 / 4) 0 1 = -4 / 3 := by
  have h9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp [twoGroupWald, waldStat, unnormalizedMeanVariance, groupMeanHat, groupSize, groupSamples,
    Finset.filter_insert, Finset.filter_singleton, Fin.univ_succ]
  norm_num [h9]

/-- The local false discovery rate is `π₀ f₀(t) / f(t)`. -/
example : empiricalLocalFDR (9 / 10) (fun _ => 2) (fun _ => 3) 0 = 3 / 5 := by
  norm_num [empiricalLocalFDR]

/-! ### Empirical quantiles -/

/-- `2` is an empirical median of `1, 2, 3`. -/
example : IsEmpiricalQuantile ![(1 : ℝ), 2, 3] (1 / 2) 2 := by
  unfold IsEmpiricalQuantile
  constructor <;> norm_num [Finset.filter_insert, Finset.filter_singleton, Fin.univ_succ]

/-- `1` is not: only one of the three values is at most `1`, fewer than `3 / 2`. -/
example : ¬ IsEmpiricalQuantile ![(1 : ℝ), 2, 3] (1 / 2) 1 := by
  unfold IsEmpiricalQuantile
  norm_num [Finset.filter_insert, Finset.filter_singleton, Fin.univ_succ]

/-- Every nonempty list of values has an empirical `p`-quantile for `0 < p < 1`: the least value
`t` with at least `p j` values at most `t`. -/
private lemma exists_isEmpiricalQuantile {j : ℕ} (hj : 0 < j) (z : Fin j → ℝ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) : ∃ q, IsEmpiricalQuantile z p q := by
  classical
  set S : Finset ℝ := Finset.univ.image z with hSdef
  have hzS : ∀ g, z g ∈ S := fun g => Finset.mem_image_of_mem z (Finset.mem_univ g)
  have hS : S.Nonempty := ⟨z ⟨0, hj⟩, hzS _⟩
  set A : Finset ℝ := S.filter fun t => p * j ≤ (Finset.univ.filter fun g => z g ≤ t).card
    with hAdef
  have hA : A.Nonempty := by
    refine ⟨S.max' hS, Finset.mem_filter.2 ⟨S.max'_mem hS, ?_⟩⟩
    rw [Finset.filter_true_of_mem fun g _ => S.le_max' _ (hzS g), Finset.card_univ,
      Fintype.card_fin]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  set q := A.min' hA with hq
  have hlo : p * j ≤ (Finset.univ.filter fun g => z g ≤ q).card :=
    (Finset.mem_filter.1 (A.min'_mem hA)).2
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin j))) (fun g => q ≤ z g)
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  have hlt : (((Finset.univ : Finset (Fin j)).filter fun g => ¬ q ≤ z g).card : ℝ) < p * j := by
    rcases Finset.eq_empty_or_nonempty
        ((Finset.univ : Finset (Fin j)).filter fun g => ¬ q ≤ z g) with h | h
    · rw [h, Finset.card_empty, Nat.cast_zero]
      exact mul_pos hp0 (Nat.cast_pos.2 hj)
    · set T := S.filter fun t => t < q with hT
      obtain ⟨g₀, hg₀⟩ := h
      have hTne : T.Nonempty :=
        ⟨z g₀, Finset.mem_filter.2 ⟨hzS g₀, not_le.1 (Finset.mem_filter.1 hg₀).2⟩⟩
      have htT := T.max'_mem hTne
      have htq : T.max' hTne < q := (Finset.mem_filter.1 htT).2
      have hnA : T.max' hTne ∉ A := fun hmem => absurd (A.min'_le _ hmem) (not_le.2 htq)
      have hcard : ¬ p * j ≤
          ((Finset.univ : Finset (Fin j)).filter fun g => z g ≤ T.max' hTne).card :=
        fun hle => hnA (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 htT).1, hle⟩)
      have hsub : ((Finset.univ : Finset (Fin j)).filter fun g => ¬ q ≤ z g) ⊆
          (Finset.univ : Finset (Fin j)).filter fun g => z g ≤ T.max' hTne := by
        intro g hg
        have hgq : z g < q := not_le.1 (Finset.mem_filter.1 hg).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ g,
          T.le_max' _ (Finset.mem_filter.2 ⟨hzS g, hgq⟩)⟩
      exact lt_of_le_of_lt (Nat.cast_le.2 (Finset.card_le_card hsub)) (not_le.1 hcard)
  have hsplit' : (((Finset.univ : Finset (Fin j)).filter fun g => q ≤ z g).card : ℝ) +
      (((Finset.univ : Finset (Fin j)).filter fun g => ¬ q ≤ z g).card : ℝ) = j := by
    exact_mod_cast hsplit
  refine ⟨q, ?_⟩
  unfold IsEmpiricalQuantile
  exact ⟨hlo, by linarith⟩

/-- A quantile routine: an empirical `p`-quantile wherever the theorem requires one. -/
private noncomputable def quantile (j : ℕ) (z : Fin j → ℝ) (p : ℝ) : ℝ :=
  if h : 0 < j ∧ 0 < p ∧ p < 1 then (exists_isEmpiricalQuantile h.1 z h.2.1 h.2.2).choose
  else 0

private lemma quantile_spec (j : ℕ) (z : Fin j → ℝ) (p : ℝ) (hj : 0 < j) (hp0 : 0 < p)
    (hp1 : p < 1) : IsEmpiricalQuantile z p (quantile j z p) := by
  unfold quantile
  split_ifs with h
  · exact (exists_isEmpiricalQuantile h.1 z h.2.1 h.2.2).choose_spec
  · exact absurd ⟨hj, hp0, hp1⟩ h

/-! ### The theorem applies -/

/-- Zero means give the Poisson law with mean `0`, so the pseudo-experiment is a probability
measure. -/
private lemma isProbabilityMeasure_pseudoExperiment_zero (m : ℝ) :
    IsProbabilityMeasure
      (pseudoExperiment (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 2) => (0 : ℝ≥0)) m) := by
  have : IsProbabilityMeasure (countLaw 1 0 (Real.exp m)) := by
    rw [countLaw, ite_eq_left rfl]
    infer_instance
  unfold pseudoExperiment
  simp only [NNReal.coe_zero]
  infer_instance

/-- One gene, two samples in one group with exposures `2`, Gamma mean `3` and dispersion `1/4`,
and one pseudo-dataset with zero means, on the space of pseudo-datasets carrying their own law and
the identity map: every hypothesis holds, and the theorem gives the count law mean `3 · 2 = 6`
and variance `6 + 36/4 = 15`, and the Gamma law mean `3` and squared coefficient of
variation `1/4`. -/
example :
    (∫ r, (r : ℝ) ∂countLaw 2 3 (1 / 4)) = 6 ∧
      variance (fun r : ℕ => (r : ℝ)) (countLaw 2 3 (1 / 4)) = 15 ∧
      (∫ θ, θ ∂expressionLaw 3 (1 / 4)) = 3 ∧
      variance (fun θ : ℝ => θ) (expressionLaw 3 (1 / 4)) / 3 ^ 2 = 1 / 4 := by
  have hP := isProbabilityMeasure_pseudoExperiment_zero
    (quantile 1 ((fun _ _ => 0 : (Fin 1 → Fin 2 → ℕ) → Fin 1 → ℝ) fun _ _ => 0) (1 / 2))
  have h := log_normal_empirical_bayes_dispersion
    (pseudoExperiment (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 2) => (0 : ℝ≥0))
      (quantile 1 ((fun _ _ => 0 : (Fin 1 → Fin 2 → ℕ) → Fin 1 → ℝ) fun _ _ => 0) (1 / 2)))
    1 2 1 1 one_pos one_pos (fun _ _ => 0) (fun _ => 2)
    (fun _ => 0) (fun _ => two_pos) (fun a => ⟨0, by simp [groupSamples, Fin.fin_one_eq_zero a]⟩)
    (fun _ _ => 3) (fun _ => 1 / 4) (fun _ _ => by norm_num) (fun _ => by norm_num) 0 1 one_pos
    quantile quantile_spec (fun _ _ => 0) (fun _ _ _ => 0) id HasLaw.id
  obtain ⟨ω, hω⟩ := h.exists
  obtain ⟨h1, -⟩ := hω
  obtain ⟨-, -, hmean, hvar, hgmean, hgcv⟩ := h1 0 0
  refine ⟨?_, ?_, hgmean, hgcv⟩
  · rw [hmean]
    norm_num
  · rw [hvar]
    norm_num

end DomainsTest.Biology.Omics.LogNormalDispersionShrinkageEmpiricalBayes
