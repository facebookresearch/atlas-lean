/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# Seasonal yield under water stress

The water account supplies two depths. The empirical response is a function of a further
input, the seasonal response factor, with the account held fixed.
-/

namespace EarthScience

/-- **Empirical yield response to water deficit.** Fix a crop on a field of area `A > 0`
for its entire growing season `[t₀, t₁]` with `t₀ < t₁`. Keep conditions other than water
at reference levels. Supply the positive maximum yield `Ym` without water limitation and
matching seasonal ET depths in mm: actual `Ea` and standard for this crop `Ec` (not grass
reference ET), with `Ec > 0` and `0 ≤ Ea ≤ Ec`.

The returned function takes a dimensionless seasonal factor `k > 0` with
`k * (1 - Ea / Ec) ≤ 1`. It predicts `Ym * (1 - k * (1 - Ea / Ec))` in the same mass per
area units as `Ym`, without clipping. This is nonnegative, has relative loss
`k * (1 - Ea / Ec)` and equals `Ym` when `Ea = Ec`. If `Ea / Ec < 1`, the relative yields
for distinct admissible `k₁`, `k₂` differ by the nonzero `(k₂ - k₁) * (1 - Ea / Ec)`.
Area, season order and `0 ≤ Ea ≤ Ec` restrict the inputs but are not needed in the algebra.

Source: [R. G. Allen, L. S. Pereira, D. Raes and M. Smith, *Crop Evapotranspiration*
(FAO 56, 1998, Ch. 8, Eq. 90 and Table 24)][allen1998crop]. The seasonal totals replace
averages over the same interval. The nonnegative domain is imposed here; the yield formula,
endpoint and factor comparison are derived here from the relative loss model. -/
@[expose] public noncomputable def seasonalYieldResponse (A t₀ t₁ Ym Ea Ec : ℝ)
    (_hA : 0 < A) (_ht : t₀ < t₁) (hm : 0 < Ym) (hc : 0 < Ec)
    (_ha : 0 ≤ Ea) (_hac : Ea ≤ Ec) :
    { yieldAt : { k : ℝ // 0 < k ∧ k * (1 - Ea / Ec) ≤ 1 } → ℝ //
      (∀ k, yieldAt k = Ym * (1 - k.val * (1 - Ea / Ec)) ∧
        0 ≤ yieldAt k ∧ 1 - yieldAt k / Ym = k.val * (1 - Ea / Ec) ∧
        (Ea = Ec → yieldAt k = Ym)) ∧
      (Ea / Ec < 1 → ∀ k₁ k₂, k₁ ≠ k₂ →
        yieldAt k₁ / Ym - yieldAt k₂ / Ym = (k₂.val - k₁.val) * (1 - Ea / Ec) ∧
        yieldAt k₁ / Ym - yieldAt k₂ / Ym ≠ 0) } := by
  refine ⟨fun k ↦ Ym * (1 - k.val * (1 - Ea / Ec)), ?_, ?_⟩
  · intro k
    refine ⟨rfl, mul_nonneg hm.le (sub_nonneg.mpr k.property.2), ?_, ?_⟩
    · rw [mul_div_cancel_left₀ _ hm.ne', sub_sub_cancel]
    · intro h
      simp [h, hc.ne']
  · intro hr k₁ k₂ hne
    rw [mul_div_cancel_left₀ _ hm.ne', mul_div_cancel_left₀ _ hm.ne',
      sub_sub_sub_cancel_left, ← sub_mul]
    exact ⟨rfl, mul_ne_zero (sub_ne_zero.mpr fun h ↦ hne (Subtype.ext h.symm))
      (sub_pos.mpr hr).ne'⟩

end EarthScience
