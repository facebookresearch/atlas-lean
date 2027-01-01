/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import Domains.Biology.Neuroscience.PoissonSpikeTrainRegularity

/-! Tests for `Domains.Biology.Neuroscience.PoissonSpikeTrainRegularity`. -/

open MeasureTheory ProbabilityTheory Domains.Biology.Neuroscience.PoissonSpikeTrainRegularity
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

-- Part 1 with the constant intensity `2`: up to time `3` the cumulative intensity is `6`, so the
-- count `N 6` of a rate-one Poisson process has Fano factor one.
example (N : ℝ≥0 → Ω → ℕ) (hN : IsPoissonProcess N 1 P) :
    HasLaw (N 6) (poissonMeasure 6) P ∧
      Var[fun ω ↦ (N 6 ω : ℝ); P] / P[fun ω ↦ (N 6 ω : ℝ)] = 1 := by
  have h := (fano_eq_one_and_cv P).1 N (fun _ ↦ 2) 3 hN (by norm_num) (fun _ _ ↦ by norm_num)
    intervalIntegrable_const (show (0 : ℝ) < ∫ _ in (0 : ℝ)..((3 : ℝ≥0) : ℝ), (2 : ℝ) by norm_num)
  have h6 : ∀ hp, (⟨∫ _ in (0 : ℝ)..((3 : ℝ≥0) : ℝ), (2 : ℝ), hp⟩ : ℝ≥0) = 6 := fun _ ↦ by
    ext
    norm_num
    exact_mod_cast rfl
  simp only [h6] at h
  exact h

-- Part 2: the interspike intervals of a Poisson process of rate `3` have mean `1 / 3` and
-- coefficient of variation one.
example (N : ℝ≥0 → Ω → ℕ) (hN : IsPoissonProcess N 3 P) (k : ℕ) :
    P[PoissonProcess.interarrival N k] = 1 / 3 ∧
      √(Var[PoissonProcess.interarrival N k; P]) / P[PoissonProcess.interarrival N k] = 1 := by
  obtain ⟨-, hmean, -, hcv⟩ := (fano_eq_one_and_cv P).2.1 N 3 hN (by norm_num) k
  exact ⟨by rw [hmean]; norm_num, hcv⟩

-- Part 3 with rate `2` and refractory period `1 / 2`: the mean interval is `1`, the variance is
-- `1 / 4` and the coefficient of variation is `1 / 2`.
example (p : RenewalProcess P) (E : ℕ → Ω → ℝ) (hE : ∀ k, HasLaw (E k) (expMeasure 2) P)
    (hgap : ∀ k ω, p.gap k ω = 1 / 2 + E k ω) (k : ℕ) :
    P[p.gap k] = 1 ∧ Var[p.gap k; P] = 1 / 4 ∧ √(Var[p.gap k; P]) / P[p.gap k] = 1 / 2 := by
  obtain ⟨hmean, hvar, hcv, hcv', -⟩ :=
    (fano_eq_one_and_cv P).2.2 p (1 / 2) 2 E (by norm_num) (by norm_num) hE hgap k
  refine ⟨by rw [hmean]; norm_num, by rw [hvar]; norm_num, ?_⟩
  rw [hcv, hcv']
  norm_num

-- The refractory coefficient of variation is below one for every positive rate and period.
example (p : RenewalProcess P) (τ r : ℝ) (E : ℕ → Ω → ℝ) (hτ : 0 < τ) (hr : 0 < r)
    (hE : ∀ k, HasLaw (E k) (expMeasure r) P) (hgap : ∀ k ω, p.gap k ω = τ + E k ω) (k : ℕ) :
    √(Var[p.gap k; P]) / P[p.gap k] < 1 := by
  obtain ⟨-, -, hcv, hcv', hlt⟩ := (fano_eq_one_and_cv P).2.2 p τ r E hτ hr hE hgap k
  rw [hcv, hcv']
  exact hlt
