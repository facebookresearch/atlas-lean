/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.SampleMeanSquaredDeviation
public import Mathlib.Order.Interval.Set.OrdConnected

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Residual sums of squares on disjoint intervals
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics

open Causality

variable {ι : Type*} (y : ι → ℝ)

/-- The unnormalized sum of squared deviations from `Causality.sampleMean y B` for real
observations on a finite set `B`. The empty sum is zero. -/
noncomputable def residualSumSquares (B : Finset ι) : ℝ :=
  ∑ i ∈ B, (y i - sampleMean y B) ^ 2

private theorem sampleMean_subtype (B : Finset ι) :
    FiniteProbability.sampleMean (fun i : B => y i) = sampleMean y B := by
  rw [FiniteProbability.sampleMean_eq_sum_div, Fintype.card_coe, Finset.sum_coe_sort B y]
  rfl

/-- On a nonempty finite set, the residual sum of squares equals the sample size times
the divide-by-size variance `FiniteProbability.sampleVar` on the corresponding subtype. -/
theorem residualSumSquares_eq_card_mul_sampleVar (B : Finset ι) (hB : B.Nonempty) :
    residualSumSquares y B = B.card * FiniteProbability.sampleVar (fun i : B => y i) := by
  have h : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  rw [FiniteProbability.sampleVar, Fintype.card_coe, mul_div_cancel₀ _ h, sampleMean_subtype]
  exact (Finset.sum_coe_sort B (fun i => (y i - sampleMean y B) ^ 2)).symm

private theorem sum_sq_sub_eq_residualSumSquares_add (B : Finset ι) (c : ℝ) :
    ∑ i ∈ B, (y i - c) ^ 2 =
      residualSumSquares y B + B.card * (sampleMean y B - c) ^ 2 := by
  have h := FiniteProbability.sum_sq_sub_eq_sum_sq_sub_sampleMean_add (fun i : B => y i) c
  rw [Fintype.card_coe, sampleMean_subtype, Finset.sum_coe_sort B (fun i => (y i - c) ^ 2),
    Finset.sum_coe_sort B (fun i => (y i - sampleMean y B) ^ 2)] at h
  exact h

/-- For real observations on two disjoint nonempty finite index sets, the residual sum of
squares on their union is the sum of their residual sums plus the squared difference of
means weighted by the product of the two sizes divided by their sum. -/
theorem residualSumSquares_union_of_disjoint [DecidableEq ι] (I J : Finset ι)
    (hI : I.Nonempty) (hJ : J.Nonempty) (hd : Disjoint I J) :
    residualSumSquares y (I ∪ J) = residualSumSquares y I + residualSumSquares y J +
      (I.card : ℝ) * J.card / (I.card + J.card : ℝ) * (sampleMean y I - sampleMean y J) ^ 2 := by
  have hi : 0 < (I.card : ℝ) := by exact_mod_cast hI.card_pos
  have hj : 0 < (J.card : ℝ) := by exact_mod_cast hJ.card_pos
  rw [residualSumSquares, Finset.sum_union hd, sum_sq_sub_eq_residualSumSquares_add,
    sum_sq_sub_eq_residualSumSquares_add]
  unfold sampleMean
  rw [Finset.sum_union hd, Finset.card_union_of_disjoint hd, Nat.cast_add]
  field_simp
  ring

/-- For real data `y` on `Fin n`, where `y i` is observation number `i + 1`, combining two
disjoint nonempty intervals adds a correction to the sum of their residual sums of squares.
It is the squared difference of means times the product of the lengths divided by their sum.
The order-connectedness assumptions specify the two intervals, which need not be adjacent.
The general identity `residualSumSquares_union_of_disjoint` does not require them.

Source: [Daren Wang, Yi Yu and Alessandro Rinaldo, *Univariate mean change point detection:
Penalization, CUSUM and optimality* (Appendix B, Lemma 5,
equation (20), p. 1936)][wang2020univariate] (not read; unverified). -/
theorem residualSumSquares_union_of_intervals {n : ℕ} (y : Fin n → ℝ) (I J : Finset (Fin n))
    (_hI : Set.OrdConnected (I : Set (Fin n))) (_hJ : Set.OrdConnected (J : Set (Fin n)))
    (hI : I.Nonempty) (hJ : J.Nonempty) (hd : Disjoint I J) :
    residualSumSquares y (I ∪ J) = residualSumSquares y I + residualSumSquares y J +
      (I.card : ℝ) * J.card / (I.card + J.card : ℝ) * (sampleMean y I - sampleMean y J) ^ 2 :=
  residualSumSquares_union_of_disjoint y I J hI hJ hd

end MathlibExt.Probability.Statistics
