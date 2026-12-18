/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Analysis.SpecificLimits.DiscountedSum

/-!
# Certified discounted-truncation examples

Two concrete, exact-rational error certificates for discounted finite
truncations (Atlas roadmap M15.T03, certified numerical examples only).
Both are stated with the canonical `MathlibExt.DiscountedSum.discountedValue`
and `MathlibExt.DiscountedSum.truncatedValue`, unfolded only in the proofs.
They are instances of the general discounted-truncation bound (M11.T03 /
`MathlibExt.DiscountedSum.abs_discountedValue_sub_truncatedValue_le`), not a
restatement of it: each certificate is an equality giving the exact tail value.

## Main results

* `discounted_truncation_certificate_half_five`
* `discounted_truncation_certificate_third_three`
(names in the `MathlibExt.Analysis.SpecificLimits.DiscountedTruncationCertificate`
namespace)
-/

@[expose] public section

namespace MathlibExt.Analysis.SpecificLimits.DiscountedTruncationCertificate

open MathlibExt.DiscountedSum

/-- For a real discount factor `β` with `0 ≤ β < 1`, the discounted value of the constant
real reward `c` minus its `T`-period truncation is `c * β ^ T / (1 - β)`. -/
private theorem discountedValue_sub_truncatedValue_const {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (c : ℝ) (T : ℕ) :
    discountedValue β (fun _ => c) - truncatedValue β (fun _ => c) T = c * β ^ T / (1 - β) := by
  unfold discountedValue truncatedValue
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1, ← Finset.sum_mul, geom_sum_eq hβ1.ne]
  have hβ1' : β - 1 ≠ 0 := (sub_neg.mpr hβ1).ne
  field_simp
  ring

/-- Certified numerical example (Atlas roadmap M15.T03): for discount factor
`β = 1/2`, constant reward `1`, and truncation `T = 5`, the truncation error is
exactly `(1/2)^5 / (1 - 1/2) = 1/16`. This is a concrete instance of the general
discounted-truncation bound (M11.T03 / `MathlibExt.DiscountedSum`), not a
restatement of it. -/
theorem discounted_truncation_certificate_half_five :
    |discountedValue (1 / 2) (fun _ => 1) - truncatedValue (1 / 2) (fun _ => 1) 5| = 1 / 16 := by
  rw [discountedValue_sub_truncatedValue_const (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)]
  norm_num

/-- Certified numerical example (Atlas roadmap M15.T03): for discount factor
`β = 1/3`, constant reward `2`, and truncation `T = 3`, the truncation error is
exactly `2 * (1/3)^3 / (1 - 1/3) = 1/9`. -/
theorem discounted_truncation_certificate_third_three :
    |discountedValue (1 / 3) (fun _ => 2) - truncatedValue (1 / 3) (fun _ => 2) 3| = 1 / 9 := by
  rw [discountedValue_sub_truncatedValue_const (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (1 / 3 : ℝ) < 1)]
  norm_num

end MathlibExt.Analysis.SpecificLimits.DiscountedTruncationCertificate
