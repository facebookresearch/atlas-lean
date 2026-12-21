/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Resistance acquisition in a growing drug-tolerant population

## Main definitions

* `WantedExt.Biology.ResistanceAcquisitionWanted.birthCount`: the birth-count estimate.
* `WantedExt.Biology.ResistanceAcquisitionWanted.acquisitionProb`: the acquisition probability.

## Main results

* `WantedExt.Biology.ResistanceAcquisitionWanted.acquisition_approx`: for `0 ≤ d < b`,
  `0 < μ < 1`, `0 ≤ T` and `N₀ : ℕ`, the exponential birth-count formula and the bounds
  `μ B / (1 + μ B) ≤ R ≤ μ B`. The proof uses the population mean, logarithmic and exponential
  inequalities for the lower bound, and Bernoulli's inequality for positive initial population
  for the upper bound; zero initial population gives zero births and acquisition probability.

## References

* A. N. Hata, M. J. Niederst, H. L. Archibald et al., *Tumor cells can follow distinct
  evolutionary paths to become resistant to epidermal growth factor receptor inhibition*,
  Nat. Med. 22 (2016), 262–269, Online Methods ("Mathematical modeling of evolution of T790M from
  drug tolerant cells": the model, the count `b N₀ e^{(b-d)T} / (b - d)` of births on `[0, T]`,
  and the approximation of `1 - (1 - μ)^{b N₀ e^{(b-d)T} / (b - d)}` by
  `μ b N₀ e^{(b-d)T} / (b - d)`), <https://doi.org/10.1038/nm.4040>.
-/

@[expose] public section

namespace WantedExt.Biology.ResistanceAcquisitionWanted

open MathlibExt.Probability.LinearBirthDeath

/-- **Birth-count estimate `B(T)`.** For per-capita birth rate `b`, death rate `d`, `N₀` cells at
time `0` and time `T`, `birthCount b d T N₀` is `b N₀ m(T) / (b - d)`, where `m(T)` is the mean
size at time `T` of the linear birth–death population started from one individual, written as
the sum `∑' n, n * prob b d T n` (`MathlibExt.Probability.LinearBirthDeath.prob`); that mean
is `e^{(b-d)T}` (`MathlibExt.Probability.LinearBirthDeath.hasSum_mul_prob`), so this is the
count `b N₀ e^{(b-d)T} / (b - d)` (`acquisition_approx`). Hata et al. call it "the number of
birth events from day 0 to the end of the experiment". Meaningful for `0 ≤ d < b` and `0 ≤ T`.

Source: A. N. Hata, M. J. Niederst, H. L. Archibald et al., Nat. Med. 22 (2016), 262–269,
Online Methods ("Mathematical modeling of evolution of T790M from drug tolerant cells"). -/
noncomputable def birthCount (b d T : ℝ) (N₀ : ℕ) : ℝ :=
  b * N₀ * (∑' n : ℕ, (n : ℝ) * prob b d T n) / (b - d)

/-- **Acquisition probability `R(T)`.** For per-birth resistance-mutation probability `μ`,
`acquisitionProb b d μ T N₀` is `R(T) = 1 - (1 - μ)^{B(T)}` with `B(T) = birthCount b d T N₀`:
treating the number of births as fixed at `B(T)`, with each birth's daughter mutating
independently with probability `μ`, this is the probability that at least one resistance
mutation has arisen by time `T`. Hata et al. write it `R`, "the fraction of PC9 drug tolerant
pools that acquire a T790M mutation as a function of time (`T`)". Meaningful for `0 ≤ μ ≤ 1`,
`0 ≤ d < b` and `0 ≤ T`.

Source: A. N. Hata, M. J. Niederst, H. L. Archibald et al., Nat. Med. 22 (2016), 262–269,
Online Methods ("Mathematical modeling of evolution of T790M from drug tolerant cells"). -/
noncomputable def acquisitionProb (b d μ T : ℝ) (N₀ : ℕ) : ℝ :=
  1 - (1 - μ) ^ birthCount b d T N₀

/-- **Probability of acquiring resistance in a growing drug-tolerant population.** Let
`0 ≤ d < b` be the death and birth rates of the cells of a drug-tolerant population of `N₀`
cells at time `0`, let `0 < μ < 1` be the probability that the daughter of a birth acquires a
given resistance mutation, and let `T ≥ 0`. Write `B = B(T)` for the birth-count estimate
(`birthCount b d T N₀`) and `R = R(T) = 1 - (1 - μ)^B` for the acquisition probability
(`acquisitionProb b d μ T N₀`). Then:

1. `B = b N₀ e^{(b-d)T} / (b - d)`;
2. `μ B / (1 + μ B) ≤ R ≤ μ B`, which compare `R` with the approximation `μ B`.

The upper bound's Bernoulli condition `1 ≤ B` needs no extra hypothesis: since
`e^{(b-d)T} ≥ 1` and `b / (b - d) ≥ 1`, `B ≥ N₀`, so it holds whenever `N₀ ≥ 1`; with `N₀ = 0`,
`B = R = μ B = 0` and both claims hold trivially.

Source: A. N. Hata, M. J. Niederst, H. L. Archibald et al., *Tumor cells can follow distinct
evolutionary paths to become resistant to epidermal growth factor receptor inhibition*,
Nat. Med. 22 (2016), 262–269, Online Methods ("Mathematical modeling of evolution of T790M from
drug tolerant cells": the model, the count `b N₀ e^{(b-d)T} / (b - d)` of births on `[0, T]`,
and the approximation of `1 - (1 - μ)^{b N₀ e^{(b-d)T} / (b - d)}` by
`μ b N₀ e^{(b-d)T} / (b - d)`), <https://doi.org/10.1038/nm.4040>. -/
public theorem acquisition_approx (b d μ T : ℝ) (N₀ : ℕ) (hd : 0 ≤ d) (hdb : d < b)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hT : 0 ≤ T) :
    birthCount b d T N₀ = b * N₀ * Real.exp ((b - d) * T) / (b - d) ∧
    μ * birthCount b d T N₀ / (1 + μ * birthCount b d T N₀) ≤
      acquisitionProb b d μ T N₀ ∧
    acquisitionProb b d μ T N₀ ≤ μ * birthCount b d T N₀
    := by
  have hb : 0 < b := lt_of_le_of_lt hd hdb
  have hbd : 0 < b - d := sub_pos.mpr hdb
  have hformula : birthCount b d T N₀ =
      b * N₀ * Real.exp ((b - d) * T) / (b - d) := by
    rw [birthCount, (hasSum_mul_prob hb.le hd hT).tsum_eq]
  refine ⟨hformula, ?_, ?_⟩
  · have hB : 0 ≤ birthCount b d T N₀ := by
      rw [hformula]
      positivity
    have hx : 0 ≤ μ * birthCount b d T N₀ := mul_nonneg hμ0.le hB
    have hden : 0 < 1 + μ * birthCount b d T N₀ := by positivity
    have hlog : Real.log (1 - μ) ≤ -μ := by
      have := Real.log_le_sub_one_of_pos (sub_pos.mpr hμ1)
      linarith
    have hpow : (1 - μ) ^ birthCount b d T N₀ ≤
        Real.exp (-(μ * birthCount b d T N₀)) := by
      rw [Real.rpow_def_of_pos (sub_pos.mpr hμ1)]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hlog hB]
    have hexp : 1 + μ * birthCount b d T N₀ ≤
        Real.exp (μ * birthCount b d T N₀) := by
      simpa only [add_comm] using Real.add_one_le_exp (μ * birthCount b d T N₀)
    have hinv : Real.exp (-(μ * birthCount b d T N₀)) ≤
        1 / (1 + μ * birthCount b d T N₀) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le hden hexp
    unfold acquisitionProb
    apply (div_le_iff₀ hden).mpr
    have hbound := (le_div_iff₀ hden).mp (hpow.trans hinv)
    nlinarith
  · by_cases hN : N₀ = 0
    · subst N₀
      simp [acquisitionProb, birthCount]
    · have hN1 : (1 : ℝ) ≤ N₀ := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
      have he : 1 ≤ Real.exp ((b - d) * T) :=
        Real.one_le_exp (mul_nonneg hbd.le hT)
      have hBN : (N₀ : ℝ) ≤ birthCount b d T N₀ := by
        rw [hformula]
        apply (le_div_iff₀ hbd).mpr
        have hbe := mul_le_mul_of_nonneg_left he hb.le
        have hscaled := mul_le_mul_of_nonneg_right hbe (Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)
        have hdN := mul_nonneg hd (Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)
        nlinarith
      have hBernoulli : 1 - birthCount b d T N₀ * μ ≤
          (1 - μ) ^ birthCount b d T N₀ := by
        simpa only [sub_eq_add_neg, mul_neg] using one_add_mul_self_le_rpow_one_add
          (s := -μ) (by linarith : -1 ≤ -μ) (hN1.trans hBN)
      unfold acquisitionProb
      nlinarith

end WantedExt.Biology.ResistanceAcquisitionWanted
