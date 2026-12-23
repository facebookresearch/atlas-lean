/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.ForcedExpiratoryVolumes

/-! # The reported FEV₁/FVC ratio of a spirometry session -/

@[expose] public section

namespace WantedExt.Biology.SessionSpirometryRatio

open WantedExt.Biology.ForcedExpiratoryVolumesWanted

-- The selection and division are executable for readings in e.g. ℚ. Only the real-valued
-- interface to volume–time traces needs noncomputable comparison and division.
def sessionSpirometryRatio.fromReadings {α : Type*} [LinearOrder α] [Zero α] [Div α]
    (fev₁ fvc : List (α × Bool)) : Option α := do
  let best := fun (xs : List (α × Bool)) =>
    ((xs.filter Prod.snd).map Prod.fst).max? <|> (xs.map Prod.fst).max?
  let e ← best fev₁
  let c ← best fvc
  if 0 < c then some (e / c) else none

/-- The dimensionless FEV₁/FVC ratio for one testing set, either before or after a
bronchodilator, with all volumes in the same units. The lists `fev₁` and `fvc` contain usable
readings of the respective quantities, each flagged `true` if acceptable and `false` if only
usable. Omit unusable readings. A reading need not have a usable partner. Each complete,
fully acceptable trace `(t₀, tₑ, V)` in `traces` contributes both acceptable readings from
`forcedExpiratoryVolumes`, with `tₑ ≥ t₀ + 1` in seconds. Quality is an input, not inferred.

For each quantity independently, take the largest acceptable reading, or the largest usable
one if none is acceptable. Return the selected FEV₁ divided by the selected FVC, even if they
come from different maneuvers. Return `none` if either quantity has no usable reading or the
selected FVC is nonpositive.

Source: B. L. Graham et al., [Standardization of Spirometry 2019 Update](https://doi.org/10.1164/rccm.201908-1590ST), “Reported Values,” opening paragraph and Table 9; Table 7 gives the quality criteria. -/
noncomputable def sessionSpirometryRatio (fev₁ fvc : List (ℝ × Bool))
    (traces : List ((t₀ : ℝ) × {tₑ : ℝ // t₀ + 1 ≤ tₑ} × (ℝ → ℝ)) := []) : Option ℝ :=
  let pairs := traces.map fun ⟨t₀, ⟨tₑ, h⟩, V⟩ => (forcedExpiratoryVolumes V t₀ tₑ h).1
  sessionSpirometryRatio.fromReadings (α := ℝ)
    (fev₁ ++ pairs.map fun p => (p.1, true)) (fvc ++ pairs.map fun p => (p.2, true))

end WantedExt.Biology.SessionSpirometryRatio
