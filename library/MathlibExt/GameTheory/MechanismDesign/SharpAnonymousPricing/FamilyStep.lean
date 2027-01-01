/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.CaseI1Kink
public import MathlibExt.GameTheory.MechanismDesign.HullChop

@[expose] public section

/-! # Curve-level monotonicity and value-law bridges for `apCurve`

* `apCurve_mono`, stated in `SharpAnonymousPricing.OneStep`: pointwise larger curves earn at
  least as much at every price `p ≥ 0`.
* `apRevenueAt_valueLaw` and `apRevenueAt_cons_equalRevenue`: identify measure-level anonymous
  pricing revenue `apRevenueAt` of value laws with `apCurve`. -/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

/-- For `N` curves `rr i` concave and continuous on `[0, 1]` with `0 ≤ rr i 0` and any `p`,
`apRevenueAt (fun i => valueLaw (rr i)) p = apCurve rr p`. -/
theorem apRevenueAt_valueLaw {N : ℕ} {rr : Fin N → ℝ → ℝ} (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i))
    (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1)) (h0 : ∀ i, 0 ≤ rr i 0) (p : ℝ) :
    apRevenueAt (fun i => valueLaw (rr i)) p = apCurve rr p := by
  unfold apRevenueAt apCurve
  simp only [leftCDF_valueLaw (hr _) (hc _) (h0 _)]

/-- For `b ≥ 0`, `n` curves `rr i` concave and continuous on `[0, 1]` with `0 ≤ rr i 0`, and any
`p`, `apRevenueAt (Fin.cons (equalRevenueLaw b) (fun i => valueLaw (rr i))) p = apCurve
(Fin.cons (fun q => b * (1 - q)) rr) p`. -/
theorem apRevenueAt_cons_equalRevenue {n : ℕ} {rr : Fin n → ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0) (p : ℝ) :
    apRevenueAt (Fin.cons (equalRevenueLaw b) (fun i => valueLaw (rr i))) p =
      apCurve (Fin.cons (fun q => b * (1 - q)) rr) p := by
  rw [equalRevenueLaw]
  change apRevenueAt (Fin.cons (valueLaw fun q => b * (1 - q)) (valueLaw ∘ rr)) p = _
  rw [← Fin.comp_cons]
  refine apRevenueAt_valueLaw (fun j => ?_) (fun j => ?_) (fun j => ?_) p
  · exact Fin.cases (equalRevenue_concave b) hr j
  · exact Fin.cases (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)) hc j
  · exact Fin.cases (by simp [hb]) h0 j

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
