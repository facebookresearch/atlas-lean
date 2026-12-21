/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic

/-! # Forced expiratory volumes from a volume–time trace

The ordered volume record
`WantedExt.Biology.ForcedExpiratoryVolumesWanted.forcedExpiratoryVolumes` of a forced expiration,
`(FEV₁, FVC)`, read off a cumulative expired-volume trace and bundled with its two coordinates. The
declaration keeps the full name under which it was stated as a wanted definition, so its page
stays linked.
-/

@[expose] public section

namespace WantedExt.Biology.ForcedExpiratoryVolumesWanted

/-- The ordered volume record `(FEV₁, FVC)` of a complete acceptable forced expiration
starting at maximal inspiration. The input `V` is cumulative expired volume from that initial
lung volume, in liters at BTPS (body temperature, ambient barometric pressure, saturated with
water vapor); time is measured in seconds. The input `t₀` is the standard's back-extrapolated
time origin, where the tangent at peak expiratory flow meets the time axis, and `tₑ` is the
end of forced expiration. These are measurement conventions for the inputs, not a procedure
for determining maneuver acceptability or extracting the time origin from an arbitrary function.

The hypothesis `hDuration` ensures that the trace lasts at least one second after `t₀`.
The first coordinate is `V (t₀ + 1)` and the second is `V tₑ`, both volumes rather than flow
rates. The actual trace may have positive volume at `t₀`: its back-extrapolated volume is
included in FEV₁, so `V t₀` is not subtracted. The definition presupposes acceptable start
and end conditions; it does not salvage an incomplete trace.

Source: B. L. Graham et al., "Standardization of Spirometry 2019 Update",
American Journal of Respiratory and Critical Care Medicine 200 (2019), e70–e88,
Introduction (FVC and FEV₁), "Within-Maneuver Evaluation" (Figure 1 and Time 0), and
"BTPS Adjustment", https://doi.org/10.1164/rccm.201908-1590ST. -/
@[nolint unusedArguments]
def forcedExpiratoryVolumes (V : ℝ → ℝ) (t₀ tₑ : ℝ)
    (hDuration : t₀ + 1 ≤ tₑ) :
    {record : ℝ × ℝ // record.1 = V (t₀ + 1) ∧ record.2 = V tₑ} :=
  ⟨(V (t₀ + 1), V tₑ), rfl, rfl⟩

end WantedExt.Biology.ForcedExpiratoryVolumesWanted
