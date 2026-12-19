/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CompletelyAdditiveHeightCanonicalSeqPlanePartitionProfileGrowth
import Mathlib.Analysis.Asymptotics.Theta

/-!
# Tests for plane partition profile growth

The four growth conclusions give a normalized harmonic limit, logarithmically rescaled
harmonic growth, and two comparisons for the mean height.

Source: Hartosh Singh Bal, *Completely Additive Height Functions: Profile Laws, Matula Bounds,
and Inverse Growth*, INTEGERS 26 (2026), Article A116, Corollary 4.
-/

namespace MathlibExtTest.NumberTheory.CompletelyAdditiveHeightCanonicalSeqPlanePartitionProfileGrowth

open Filter Asymptotics MetaMathlibExt
open scoped Topology

private noncomputable abbrev S (x : ℝ) :=
  ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (canonicalSeqHeight (fun k => k) p : ℝ) / p

private noncomputable abbrev F (x : ℝ) :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (canonicalSeqHeight (fun k => k) n : ℝ)

example : Tendsto
    (fun x : ℝ => S x / (2 * Real.sqrt 2 *
      (Real.sqrt (Nat.primeCounting ⌊x⌋₊) / Real.log (Nat.primeCounting ⌊x⌋₊))))
    atTop (𝓝 1) := by
  apply (isEquivalent_iff_tendsto_one ?_).mp canonicalSeq_planePartitionProfile_growth.1
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
  have hm : 2 ≤ Nat.primeCounting ⌊x⌋₊ := by
    have h := Nat.monotone_primeCounting (Nat.le_floor hx)
    norm_num [Nat.primeCounting] at h
    exact h
  have hm' : (1 : ℝ) < Nat.primeCounting ⌊x⌋₊ := by exact_mod_cast (by omega : 1 < _)
  exact (mul_pos (by positivity) (div_pos (Real.sqrt_pos.2 (by linarith))
    (Real.log_pos hm'))).ne'

example : (fun x : ℝ => S x * Real.log x ^ (3 / 2 : ℝ)) =Θ[atTop]
    (fun x : ℝ => x ^ (1 / 2 : ℝ)) := by
  refine (canonicalSeq_planePartitionProfile_growth.2.1.mul
    (isTheta_refl (fun x : ℝ => Real.log x ^ (3 / 2 : ℝ)) atTop)).trans_isEquivalent ?_
  apply Filter.EventuallyEq.isEquivalent
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (Real.log_pos hx) _).ne'

example : (fun x : ℝ => F x / x) =Θ[atTop] S := by
  refine (canonicalSeq_planePartitionProfile_growth.2.2.1.div
    (isTheta_refl (fun x : ℝ => x) atTop)).trans_isEquivalent ?_
  apply Filter.EventuallyEq.isEquivalent
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact mul_div_cancel_left₀ _ hx.ne'

example : (fun x : ℝ => F x / x) =Θ[atTop]
    (fun x : ℝ => x ^ (1 / 2 : ℝ) / Real.log x ^ (3 / 2 : ℝ)) := by
  refine (canonicalSeq_planePartitionProfile_growth.2.2.2.div
    (isTheta_refl (fun x : ℝ => x) atTop)).trans_isEquivalent ?_
  apply Filter.EventuallyEq.isEquivalent
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one]
  ring_nf
  field_simp

end MathlibExtTest.NumberTheory.CompletelyAdditiveHeightCanonicalSeqPlanePartitionProfileGrowth
