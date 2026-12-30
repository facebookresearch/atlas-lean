/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.FloorApprox
import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.FloorApproxCore
import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.FloorApproxBlocks1
import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.FloorApproxBlocks2
import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.FloorApproxBlocks3
import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.FloorApproxBlocks4
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A linear bound for the Mertens function

* `MetaMathlibExt.FloorApprox.linear`: for every real `x ≥ 0`, the Mertens function
  `M(x) = ∑_{1 ≤ k ≤ x} μ(k)` satisfies `|M(x)| ≤ 0.0038 x + 204000`;
* `MetaMathlibExt.FloorApprox.uniform`: for every real `x ≥ 1`,
  `|∑_{1 ≤ k ≤ x} μ(k) / k| ≤ 0.0057 + 408003 / x`.

The certificate for `linear` is `MetaMathlibExt.FloorApprox.bound` for two explicit lists of
positive integers below `3618` (`pos` and `neg`, at most `1103` entries each, reciprocal sums
within `10⁻⁵`), with `Y = 2^20`; the sum of the costs up to `2^20` is checked by `decide +kernel`
in 173 consecutive blocks of at most `8192` steps, each on integers packed in base `2^40`
(modules `Internal.FloorApproxBlocks1` to `Internal.FloorApproxBlocks4`).

`uniform` uses Balazard's inequality,
`MetaMathlibExt.BalazardBordelles.abs_moebiusDivSum_le_of_mertensSum` (credited there to
M. Balazard 2012 and O. Bordellès 2015, Lemma 6).
-/

namespace MetaMathlibExt.FloorApprox

open Finset Internal

section Linear

open BalazardBordelles

private lemma part173 : state 1048576 549755813912 27202872 403969 :=
  chunk4 (chunk3 (chunk2 (chunk1 start)))

/-- **A linear bound for the Mertens function.** For every real `x ≥ 0`, the Mertens function
`M(x) = ∑_{1 ≤ k ≤ x} μ(k)` (`mertensSum`) satisfies `|M(x)| ≤ 0.0038 x + 204000`. The right-hand
side is smaller than `0.3 x`, the bound of
`MetaMathlibExt.BalazardBordelles.abs_mertensSum_le_three_tenths` for `x ≥ 40`, exactly when
`x > 204000 / 0.2962` (about `688724`). -/
public theorem linear {x : ℝ} (hx : 0 ≤ x) : |mertensSum x| ≤ 0.0038 * x + 204000 := by
  obtain ⟨hp, hq, hp', hq', hs⟩ := data
  have h := bound hp hq hp' hq' hs hx 1048576
  have ht := part173.2.2 x hx
  have he := part173.1
  have hr : res pos neg 1048576 = 24 := by unfold C at he; omega
  rw [hr] at h
  norm_num only [Nat.cast_ofNat, Int.cast_ofNat, abs_of_pos (by norm_num : (0 : ℝ) < 24)] at h ht
  linarith only [hx,h,ht]

end Linear

section Uniform

open MeasureTheory BalazardBordelles Real
open scoped ArithmeticFunction.Moebius

private lemma integral_bound {x : ℝ} (hx : 1 ≤ x) :
    (∫ t in Set.Ioc (1 : ℝ) x, |mertensSum t|) ≤ 0.0019 * x ^ 2 + 204000 * x := by
  have hi : IntegrableOn (fun t : ℝ => 0.0038 * t + 204000) (Set.Ioc (1 : ℝ) x) :=
    ((continuous_const.mul continuous_id').add continuous_const).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => abs_nonneg _) hi
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      linear (zero_le_one.trans ht.1.le))).trans ?_
  rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_add
      (by exact (continuous_const.mul continuous_id').intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  linarith

/-- **A uniform bound for the weighted Möbius sum.** For every real `x ≥ 1`,
`|∑_{1 ≤ k ≤ x} μ(k) / k| ≤ 0.0057 + 408003 / x`. The right-hand side is smaller than `1`, the
bound of `MetaMathlibExt.BalazardBordelles.abs_sum_moebius_div_le_one`, exactly when
`x > 408003 / 0.9943` (about `410343`). -/
public theorem uniform {x : ℝ} (hx : 1 ≤ x) :
    |∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (μ k : ℝ) / k| ≤ 0.0057 + 408003 / x := by
  have hx0 := zero_lt_one.trans_le hx
  have hm := linear hx0.le
  have ha := abs_moebiusDivSum_le_of_mertensSum hx
  have ht : 1 / x * (∫ t in Set.Ioc (1 : ℝ) x, |mertensSum t|) ≤ 0.0019 * x + 204000 := by
    rw [one_div_mul_eq_div, div_le_iff₀ hx0]
    linarith only [integral_bound hx]
  change |moebiusDivSum x| ≤ _
  apply le_of_mul_le_mul_left _ hx0
  rw [mul_add, mul_div_cancel₀ _ hx0.ne']
  linarith only [ha,hm,ht]

end Uniform

end MetaMathlibExt.FloorApprox
