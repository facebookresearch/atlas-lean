/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Integrating terminal counts over a finite collection of thresholds -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory
open scoped ENNReal

/-- **Weighted count from tail counts.** Given two finite collections with nonnegative
real weights, suppose at each positive threshold there are at most $N$ times as many
members of the first collection above or at that threshold as of the second. Their weight
sums obey the same comparison.

Source: Local proof for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem finite_tail_sum_le {V : Type*} (X T : Finset V) (f g : V → ℝ)
    (hf : ∀ x ∈ X, 0 ≤ f x) (hg : ∀ z ∈ T, 0 ≤ g z) (N : ℕ)
    (hc : ∀ t : ℝ, 0 < t → (X.filter (fun x => t ≤ f x)).card ≤
      N * (T.filter (fun z => t ≤ g z)).card) : ∑ x ∈ X, f x ≤ N * ∑ z ∈ T, g z := by
  classical
  let I (a s : ℝ) := (Set.Ioc 0 a).indicator (fun _ => (1 : ℝ≥0∞)) s
  have hm (a : ℝ) : Measurable (I a) := measurable_const.indicator measurableSet_Ioc
  have he (a : ℝ) : (∫⁻ s : ℝ, I a s) = ENNReal.ofReal a := by
    rw [show (∫⁻ s : ℝ, I a s) = 1 * volume (Set.Ioc 0 a) from
      lintegral_indicator_const measurableSet_Ioc _, Real.volume_Ioc, sub_zero, one_mul]
  have hsum (K : Finset V) (v : V → ℝ) :
      (∫⁻ s : ℝ, ∑ x ∈ K, I (v x) s) = ∑ x ∈ K, ENNReal.ofReal (v x) := by
    rw [lintegral_finsetSum K (fun x _ => hm (v x))]; simp only [he]
  have count (K : Finset V) (v : V → ℝ) (s : ℝ) (hs : 0 < s) :
      ∑ x ∈ K, I (v x) s = ((K.filter (fun x => s ≤ v x)).card : ℝ≥0∞) := by
    simp only [I, Set.indicator_apply, Set.mem_Ioc, hs, true_and, Finset.card_filter,
      Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
  have h (s : ℝ) : ∑ x ∈ X, I (f x) s ≤ N * ∑ z ∈ T, I (g z) s := by
    by_cases hs : 0 < s
    · rw [count X f s hs, count T g s hs]; exact_mod_cast hc s hs
    · simp [I, Set.indicator_apply, Set.mem_Ioc, hs]
  have hz := lintegral_mono (μ := volume) h
  rw [hsum, lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N), hsum,
    ← ENNReal.ofReal_sum_of_nonneg hf, ← ENNReal.ofReal_sum_of_nonneg hg,
    ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)] at hz
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg N) (Finset.sum_nonneg hg))).mp hz

end MathlibExt.Probability.PercolationLocality
