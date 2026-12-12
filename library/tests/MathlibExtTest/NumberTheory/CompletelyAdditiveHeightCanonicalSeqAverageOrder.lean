/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CompletelyAdditiveHeightCanonicalSeqAverageOrder

/-!
# Tests for the average order of the canonical sequential realization

Each of the three average-order bounds is specialized to the constant profile with
multiplicity two, whose cumulative sums are exactly twice the index.

Source: Hartosh Singh Bal, *Completely Additive Height Functions: Profile Laws, Matula Bounds,
and Inverse Growth*, INTEGERS 26 (2026), Article A116, Corollary 2.
-/

namespace MathlibExtTest.NumberTheory.CompletelyAdditiveHeightCanonicalSeqAverageOrder

public section

open MetaMathlibExt Filter Asymptotics

private lemma double_profile_cumulative :
    (fun k : ℕ => (profilePartialSum (fun _ => 2) k : ℝ)) ~[atTop]
      (fun k : ℕ => 2 * (k : ℝ) ^ (1 : ℝ)) := by
  refine IsEquivalent.refl.congr_left (.of_forall fun k => ?_)
  simp [profilePartialSum, mul_comm]

theorem double_profile_prime_harmonic_growth :
    (fun x : ℝ => x * ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime,
      (canonicalSeqHeight (fun _ => 2) p : ℝ) / p) =Θ[atTop]
      (fun x : ℝ => x ^ 2 / Real.log x ^ 2) := by
  simpa only [div_one, one_add_one_eq_two, Real.rpow_two] using
    (canonicalSeq_averageOrder (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1) double_profile_cumulative).1

theorem double_profile_weighted_prime_growth :
    (fun x : ℝ => ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime,
      (canonicalSeqHeight (fun _ => 2) p : ℝ) * (Real.log x / Real.log p)) =Θ[atTop]
      (fun x : ℝ => x ^ 2 / Real.log x ^ 2) := by
  simpa only [div_one, one_add_one_eq_two, Real.rpow_two] using
    (canonicalSeq_averageOrder (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1) double_profile_cumulative).2.1

theorem double_profile_summatory_growth :
    (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (canonicalSeqHeight (fun _ => 2) n : ℝ)) =Θ[atTop]
      (fun x : ℝ => x ^ 2 / Real.log x ^ 2) := by
  simpa only [div_one, one_add_one_eq_two, Real.rpow_two] using
    (canonicalSeq_averageOrder (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1) double_profile_cumulative).2.2

end

end MathlibExtTest.NumberTheory.CompletelyAdditiveHeightCanonicalSeqAverageOrder
