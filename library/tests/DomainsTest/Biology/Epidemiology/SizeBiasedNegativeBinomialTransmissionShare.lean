/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SizeBiasedNegativeBinomialTransmissionShare
import MathlibExt.MeasureTheory.Integral.IntervalIntegral.NatFloor

/-!
# Tests for size-biased negative-binomial offspring and transmission tails

For mean and dispersion equal to one, the atoms include zero and positive counts.
At the fractional threshold `9 / 5`, the cumulative transmission share is `1 / 5`,
the cumulative population probability is `7 / 10`, and the population tail is `3 / 10`.
The theorem identifies the weighted tail share as `4 / 5`.

Sources: A. Endo, CMMID COVID-19 Working Group, S. Abbott, A. J. Kucharski and S. Funk,
"Estimating the overdispersion in COVID-19 transmission using outbreak sizes outside China",
Wellcome Open Research (2020), Methods: "Model" and "Proportion responsible for 80% of
secondary transmissions", https://doi.org/10.12688/wellcomeopenres.15842.3;
J. O. Lloyd-Smith, S. J. Schreiber, P. E. Kopp and W. M. Getz, "Superspreading and the effect
of individual variation on disease emergence", Nature (2005),
https://doi.org/10.1038/nature04153.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.SizeBiasedNegativeBinomialTransmissionShare

open MeasureTheory
open MathlibExt.Biology.Epidemiology.Superspreading
open WantedExt.Biology.SizeBiasedNegativeBinomialWanted

example : (0 : ℝ) / 1 * nbPmf 1 1 0 = 0 := by
  simpa only [Nat.cast_zero, eq_self_iff_true, ite_true] using
    (nbPmf_sizeBias_transmissionShare 1 1 zero_lt_one zero_lt_one).1 0

example : (1 : ℝ) / 1 * nbPmf 1 1 1 = 1 / 4 := by
  have h := (nbPmf_sizeBias_transmissionShare 1 1 zero_lt_one zero_lt_one).1 1
  convert h using 1 <;> norm_num [nbPmf]

example : (3 : ℝ) / 1 * nbPmf 1 1 3 = nbPmf 2 2 2 := by
  convert (nbPmf_sizeBias_transmissionShare 1 1 zero_lt_one zero_lt_one).1 3 using 1
  norm_num

private lemma shifted_cumulative :
    (∫ x in (0 : ℝ)..(4 / 5), nbPmf 2 2 ⌊x⌋₊) = 1 / 5 := by
  calc
    (∫ x in (0 : ℝ)..(4 / 5), nbPmf 2 2 ⌊x⌋₊) = ∫ _ in (0 : ℝ)..(4 / 5), (1 / 4 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [Nat.floor_eq_zero.mpr (by linarith [hx.2])]
      norm_num [nbPmf]
    _ = 1 / 5 := by norm_num

private lemma transmission_at_threshold :
    (1 / (1 : ℝ)) * (∫ x in (0 : ℝ)..(9 / 5), (⌊x⌋₊ : ℝ) * nbPmf 1 1 ⌊x⌋₊) =
      1 - (4 / 5 : ℝ) := by
  have h := (nbPmf_sizeBias_transmissionShare 1 1 zero_lt_one zero_lt_one).2.1
    (9 / 5) (by norm_num)
  norm_num at h ⊢
  rw [h, shifted_cumulative]

example : (1 / (1 : ℝ)) *
    (∫ x in (0 : ℝ)..(9 / 5), (⌊x⌋₊ : ℝ) * nbPmf 1 1 ⌊x⌋₊) = 1 / 5 := by
  convert transmission_at_threshold using 1
  norm_num

private lemma population_cumulative :
    (∫ x in (0 : ℝ)..(9 / 5), nbPmf 1 1 ⌊x⌋₊) = 7 / 10 := by
  have hfirst : (∫ x in (0 : ℝ)..1, nbPmf 1 1 ⌊x⌋₊) = 1 / 2 := by
    convert intervalIntegral.integral_comp_natFloor_succ (nbPmf 1 1) 0 using 1 <;>
      norm_num [nbPmf]
  have hsecond : (∫ x in (1 : ℝ)..(9 / 5), nbPmf 1 1 ⌊x⌋₊) = 1 / 5 := by
    calc
      (∫ x in (1 : ℝ)..(9 / 5), nbPmf 1 1 ⌊x⌋₊) = ∫ _ in (1 : ℝ)..(9 / 5), (1 / 4 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (by norm_num)] at hx
        have hfloor : ⌊x⌋₊ = 1 :=
          (Nat.floor_eq_iff (by linarith [hx.1])).mpr
            ⟨by simpa using hx.1, by norm_num; linarith [hx.2]⟩
        rw [hfloor]
        norm_num [nbPmf, Ring.choose_one_right]
      _ = 1 / 5 := by norm_num
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_comp_natFloor (nbPmf 1 1) 0 1)
    (intervalIntegrable_comp_natFloor (nbPmf 1 1) 1 (9 / 5))
  linarith

example : populationTail 1 1 (9 / 5) ∈ Set.Icc (0 : ℝ) 1 ∧
    populationTail 1 1 (9 / 5) = 3 / 10 ∧
    1 - populationTail 1 1 (9 / 5) = 7 / 10 ∧
    (1 / (1 : ℝ)) *
      (∫ x in Set.Ioi (9 / 5 : ℝ), (⌊x⌋₊ : ℝ) * nbPmf 1 1 ⌊x⌋₊) = 4 / 5 := by
  obtain ⟨hbound, hcomplement, htail⟩ :=
    (nbPmf_sizeBias_transmissionShare 1 1 zero_lt_one zero_lt_one).2.2
      (9 / 5) (by norm_num) transmission_at_threshold
  rw [population_cumulative] at hcomplement
  exact ⟨hbound, by linarith, hcomplement, htail⟩

end DomainsTest.Biology.Epidemiology.SizeBiasedNegativeBinomialTransmissionShare
