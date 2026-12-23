/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.ForcedExpiratoryVolumes

/-! # Within-session repeatability of forced expiratory volumes

The 2019 ATS/ERS repeatability criterion for FEV₁ or FVC in one testing set.

## References

[B. L. Graham et al., *Standardization of Spirometry 2019 Update*
(Table 7, repeatability row;
Between-Maneuver Evaluation)][graham2019spirometry] (not read; unverified).
-/

@[expose] public section

namespace Domains.Biology.Physiology

open WantedExt.Biology.ForcedExpiratoryVolumesWanted

/-- Repeatability for FVC if `useFVC` is true and FEV₁ otherwise. The indices `Fin n`
enumerate exactly the maneuvers with acceptable readings for the chosen quantity in one
pre- or one post-bronchodilator set. Each `V i` records cumulative expired volume in liters
at BTPS, with back-extrapolated origin `t₀ i` and end `tₑ i` at least one second later.

Two distinct maneuvers must supply the largest and second largest readings, allowing ties.
Their gap must be at most 0.150 L for `age` over six years, and at most the greater of
0.100 L and 10% of the largest reading for `age` six years or younger.

Source: [B. L. Graham et al., *Standardization of Spirometry 2019 Update*
(Table 7, repeatability row;
Between-Maneuver Evaluation)][graham2019spirometry] (not read; unverified). -/
def spirometryRepeatable {n : ℕ} (age : ℝ) (useFVC : Bool) (V : Fin n → ℝ → ℝ)
    (t₀ tₑ : Fin n → ℝ) (hDuration : ∀ i, t₀ i + 1 ≤ tₑ i) : Prop :=
  let reading (i : Fin n) :=
    let volumes := (forcedExpiratoryVolumes (V i) (t₀ i) (tₑ i) (hDuration i)).val
    if useFVC then volumes.2 else volumes.1
  ∃ i j, i ≠ j ∧ reading j ≤ reading i ∧ (∀ k, k ≠ i → reading k ≤ reading j) ∧
    reading i - reading j ≤ if 6 < age then 3 / 20 else max (1 / 10) (reading i / 10)

end Domains.Biology.Physiology
