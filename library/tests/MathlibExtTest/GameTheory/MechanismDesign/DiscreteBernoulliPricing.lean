/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.DiscreteBernoulliPricing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MeasureTheory Set Finset
open scoped ENNReal

/-! # Clients for the discrete pricing boundary -/

example : anonymousPricingBenchmark (geometricBernoulli 0) = 0 := by
  apply le_antisymm _ zero_le
  apply (anonymousPricingBenchmark_le_iff _).mpr
  intro p _
  simp [expectedAnonymousRevenue_eq]

example : sequentialPostedPriceBenchmark (geometricBernoulli 0) = 0 := by
  apply le_antisymm _ zero_le
  unfold sequentialPostedPriceBenchmark
  exact iSup₂_le fun _ _ => by simp [sequentialPostedPriceRevenue_eq]

-- Acceptance at the lower buyer's atom matters at p = 4.
example : (∫ b, anonymousReceipt 4 b ∂Measure.pi (geometricBernoulli 2)) = 11 / 8 := by
  classical
  have hb {n : ℕ} (i : Fin n) :=
    geometricBernoulli_real_apply i (s := Iio (4 : ℝ)) measurableSet_Iio
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_two, hb, hb]
  norm_num [geometricHigh, geometricMass, Fin.val_zero, Fin.val_one]

-- Offer 4 then 8: the second bidder is reached with probability 3/4.
example : sequentialPostedPriceRevenue (geometricBernoulli 2) 1
    (fun i => geometricHigh i) = 7 / 4 := by
  let σ : Equiv.Perm (Fin 2) := 1
  change sequentialPostedPriceRevenue (geometricBernoulli 2) σ _ = _
  rw [sequentialPostedPriceRevenue_eq, Fin.sum_univ_two]
  have h0 : univ.filter (fun j => σ.symm j < σ.symm 0) = ∅ := by
    ext j
    simp [σ, Equiv.Perm.one_def]
  have h1 : univ.filter (fun j => σ.symm j < σ.symm 1) = {0} := by
    ext j
    fin_cases j <;> simp [σ, Equiv.Perm.one_def]
  rw [h0, h1, Finset.prod_empty, Finset.prod_singleton]
  classical
  have hi {n : ℕ} (i : Fin n) := geometricBernoulli_real_apply i
    (s := Ici (geometricHigh i)) measurableSet_Ici
  have ho {n : ℕ} (i j : Fin n) := geometricBernoulli_real_apply i
    (s := Iio (geometricHigh j)) measurableSet_Iio
  rw [hi, hi, ho]
  norm_num [geometricHigh, geometricMass, Fin.val_zero, Fin.val_one]

example : (reciprocalBernoulliPrior 4 (by norm_num)).IsRevenueCurve
    (reciprocalBernoulliPolygon 4) ∧
    ConcaveOn ℝ (Set.Icc 0 1) (reciprocalBernoulliPolygon 4) ∧
    ¬ ConcaveOn ℝ (Set.Icc 0 1) (fun q => q * reciprocalBernoulliUpperQuantile 4 q) :=
  ⟨reciprocalBernoulliPrior_isRevenueCurve (by norm_num), reciprocalBernoulliPolygon_concave 4,
    reciprocalBernoulli_rawRevenue_not_concave (by norm_num)⟩
