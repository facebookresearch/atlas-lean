/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.PowerSeries.BinomLog
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Tactic.NormNum

/-! Tests of binomial log-convexity, including the first positive center. -/

open BinomLog Finset PowerSeries MetaMathlibExt
open MathlibExt.Algebra.PowerSeries.KaluzaCoefficientBoundsWanted

-- Recover the positive-radius statement with the original center index and explicit sum.
example (a b : PowerSeries ℝ)
    (_ra : 0 < (FormalMultilinearSeries.ofScalars ℝ (fun n => coeff n a)).radius)
    (_rb : 0 < (FormalMultilinearSeries.ofScalars ℝ (fun n => coeff n b)).radius)
    (ha : HasPositiveLogConvexCoefficients a) (hb : HasPositiveLogConvexCoefficients b)
    (m : ℕ) (hm : 1 ≤ m) :
    let u (n : ℕ) := ∑ i ∈ range (n + 1), (n.choose i : ℝ) * coeff i a * coeff (n - i) b
    u m ^ 2 ≤ u (m - 1) * u (m + 1) := by
  obtain _ | n := m
  · exact absurd hm (by decide)
  simpa only [coeff_binomialProduct, Nat.succ_sub_one] using result a b ha hb n

-- Apply the theorem at the first center to the all-ones series.
example :
    let a := PowerSeries.mk fun _ => (1 : ℝ)
    coeff 1 (binomialProduct a a) ^ 2 ≤
      coeff 0 (binomialProduct a a) * coeff 2 (binomialProduct a a) := by
  intro a
  have h : HasPositiveLogConvexCoefficients a := by simp [HasPositiveLogConvexCoefficients, a]
  exact result a a h h 0

-- The scale factor need not be one. For factorials it is already 1/2 at the first step.
example :
    let f (i j : ℕ) := ((i + j).factorial : ℝ)
    mix f 1 ^ 2 ≤ mix f 0 * (1 / 2 * mix f 2) := by
  intro f
  apply aggregate f 0 (1 / 2) (by norm_num) (fun _ _ => Nat.cast_nonneg _)
  rintro i j hij
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hij
  norm_num [step, f, Nat.factorial]
