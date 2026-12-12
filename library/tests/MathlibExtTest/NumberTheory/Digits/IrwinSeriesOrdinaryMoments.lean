/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.IrwinSeriesMeasuresIntegralIrwinMeasureSucc
import MathlibExt.NumberTheory.Digits.IrwinSeriesOrdinaryMoments

/-! # Tests for the ordinary-moment series for an Irwin prefix -/

namespace MathlibExtTest.NumberTheory.Digits.IrwinSeriesOrdinaryMoments

open Bornology Filter MeasureTheory MetaMathlibExt Set
open MathlibExt.Analysis.Series.RiemannRearrangementWanted (OrderedHasSum orderedHasSum_iff)

-- Compute the binary zero-index integrals from the digit decomposition, not the moment series.
private theorem binaryZero_integral (f : ℝ → ℝ) :
    (∫ x in Ico (0 : ℝ) 1, f x ∂irwinMeasure 2 1 0 (by decide)) = 2 * f 0 := by
  let μ := (irwinMeasure 2 1 0 (by decide)).restrict (Ico (0 : ℝ) 1)
  have : IsFiniteMeasure (irwinMeasure 2 1 0 (by decide)) :=
    isFiniteMeasure_irwinMeasure_of_summable 2 1 0 (by decide)
      (summable_stringWeight 2 1 0 (by decide) (by decide))
  have hdecomp (g : ℝ → ℝ) (hg : Measurable g)
      (hbounded : Bornology.IsBounded (g '' Ico (0 : ℝ) 2)) :
      (∫ x, g (2 * x) ∂μ) = g 0 + (1 / 2 : ℝ) * ∫ x, g x ∂μ := by
    simpa [μ, Finset.sum_range_succ] using
      integral_irwinMeasure_zero 2 1 (by decide) (by decide) g hg hbounded
  have hmass : (∫ _, (1 : ℝ) ∂μ) = 2 := by
    have hbounded : Bornology.IsBounded ((fun _ : ℝ ↦ (1 : ℝ)) '' Ico (0 : ℝ) 2) :=
      isBounded_singleton.subset (image_subset_iff.mpr fun _ _ ↦ mem_singleton 1)
    have h := hdecomp (fun _ ↦ 1) measurable_const hbounded
    linarith
  have hmoment : (∫ x, x ∂μ) = 0 := by
    have h := hdecomp id measurable_id (by simpa using Metric.isBounded_Ico (0 : ℝ) 2)
    simp only [id_eq, zero_add] at h
    rw [integral_const_mul] at h
    linarith
  have hnonneg : 0 ≤ᵐ[μ] (fun x : ℝ ↦ x) :=
    (ae_restrict_mem (μ := irwinMeasure 2 1 0 (by decide)) measurableSet_Ico).mono fun _ hx ↦ hx.1
  have hi : Integrable (fun x : ℝ ↦ x) μ :=
    continuous_id.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hnonneg hi).mp hmoment
  change (∫ x, f x ∂μ) = _
  calc
    _ = ∫ _, f 0 ∂μ := integral_congr_ae (hzero.mono fun _ hx ↦ congrArg f hx)
    _ = _ := by
      rw [mul_comm 2, ← hmass, ← integral_const_mul]
      simp

-- Evaluate the prefix reciprocal sum independently via Proposition 4 and the binary measure.
example : HasSum (leadingReciprocalTerm 2 1 1 1) 2 := by
  have h := integral_eq_leadingReciprocal_hasSum 2 1 (by decide) (by decide) 1 0 (by decide)
  have hcount : digitCount 2 1 1 = 1 := by decide
  rw [hcount, add_zero, binaryZero_integral] at h
  norm_num at h
  exact h

-- The moment series is `2, 0, 0, …`; every nonempty ordered partial sum is exactly `2`.
example : OrderedHasSum
    (fun m : ℕ ↦ (-1 : ℝ) ^ m * ordinaryMoment 2 1 (1 - digitCount 2 1 1) m (by decide) /
      (1 : ℝ) ^ (m + 1)) 2 := by
  have hcount : digitCount 2 1 1 = 1 := by decide
  simp_rw [hcount, Nat.sub_self, ordinaryMoment_eq_integral, binaryZero_integral]
  refine (orderedHasSum_iff _ _).2 (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  cases N with
  | zero => omega
  | succ N => simp [Finset.sum_range_succ', zero_pow]

-- A binary prefix of `1` in a number with two `1`s leaves one `1` in the suffix.
example : ∃ S : ℝ,
    HasSum (leadingReciprocalTerm 2 1 2 1) S ∧
      OrderedHasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * ordinaryMoment 2 1 1 m (by decide)) S := by
  have hres : 2 - digitCount 2 1 1 = 1 := by decide
  simpa only [hres, Nat.cast_one, one_pow, div_one] using
    leadingReciprocal_hasSum_ordinaryMoments 2 1 (by decide) (by decide) 2 1
      (by decide) (by decide)

-- Independently, splitting on the first suffix digit gives `2u = u / 2 + 1`.
example :
    ordinaryMoment 2 1 (2 - digitCount 2 1 1) 1 (by decide) = 2 / 3 ∧
      (-1 : ℝ) ^ 1 * ordinaryMoment 2 1 (2 - digitCount 2 1 1) 1 (by decide) /
        (1 : ℝ) ^ (1 + 1 : ℕ) = -(2 / 3) := by
  have hres : 2 - digitCount 2 1 1 = 1 := by decide
  have hmoment : ordinaryMoment 2 1 1 1 (by decide) = 2 / 3 := by
    rw [ordinaryMoment_eq_integral]
    simp only [pow_one]
    have hsplit :
        (∫ x in Ico (0 : ℝ) 1, 2 * x ∂irwinMeasure 2 1 1 (by decide)) =
          (1 / 2 : ℝ) * (∫ x in Ico (0 : ℝ) 1, x ∂irwinMeasure 2 1 1 (by decide)) +
          (1 / 2 : ℝ) * (∫ x in Ico (0 : ℝ) 1, 1 + x ∂irwinMeasure 2 1 0 (by decide)) := by
      simpa [Finset.sum_range_succ] using
        integral_irwinMeasure_succ 2 1 (by decide) (by decide) id measurable_id
          (by simpa using Metric.isBounded_Ico (0 : ℝ) 2) 1 (by decide)
    rw [integral_const_mul, binaryZero_integral (fun x ↦ 1 + x)] at hsplit
    linarith
  rw [hres, hmoment]
  norm_num

end MathlibExtTest.NumberTheory.Digits.IrwinSeriesOrdinaryMoments
