/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Saturation entropy profile constraint

The condition that Emanuel, Neelin and Bretherton put on the ambient air in their linearised model
of a convecting atmosphere.

## i. Overview

In the model, a parcel that starts below cloud base keeps its specific entropy as it rises and is
saturated in the cloud. The constraint is about the ambient air of the convecting layer above cloud
base: at every level, its specific entropy at saturation equals the entropy of that parcel.

The definition takes both entropies as given, on one scale with a common reference value. It uses no
formula for them in terms of temperature, and it does not derive the equality from the assumptions
on the parcel.

## ii. Key results

- `EarthScience.SaturationEntropyProfileConstraint`: the constraint, for the pressures of a layer, a
  saturation entropy profile and the entropy of a parcel from below cloud base.

## iii. Table of contents

- A. The constraint

## iv. References

- K. A. Emanuel, J. D. Neelin and C. S. Bretherton, *On large-scale circulations in convecting
  atmospheres*, Quarterly Journal of the Royal Meteorological Society 120 (July 1994), §4, p. 1123,
  after (17) (the parcel), and §4(a), p. 1127, before (24) (linearisation) and between (27) and (28)
  (profile equality).
- K. Emanuel, *Quasi-Equilibrium Dynamics of the Tropical Atmosphere*, in *The Global Circulation of
  the Atmosphere*, Princeton University Press (2007), chapter PDF dated 5 April 2007, §7.3.4,
  p. 195, paragraph before (7.2) (the meaning of saturation entropy).
-/

@[expose] public section

namespace EarthScience

/-! ## A. The constraint -/

/-- **Saturation entropy profile constraint.** Fix a column of the atmosphere and a time, and let
`I` be the set of pressures in the convecting layer above cloud base. Let `sStar p` be the specific
entropy at saturation for the ambient temperature and pressure at the level of pressure `p`, and let
`sb` be the actual specific entropy of a parcel starting below cloud base. The constraint says that
`I` is a nonempty interval of positive pressures and that `sStar p = sb` for every `p ∈ I`.

Both entropies are given, on one scale with a common reference value. The interval may or may not
contain its endpoints and may be a single level, and the values of `sStar` outside it play no role.
The source's model assumes that the parcel keeps its entropy as it rises and is saturated in the
cloud. The equality is a condition on the ambient profile, not a consequence proved here from those
assumptions.

Source: K. A. Emanuel, J. D. Neelin and C. S. Bretherton, *On large-scale circulations in convecting
atmospheres*, Quarterly Journal of the Royal Meteorological Society 120 (July 1994), §4, p. 1123,
after (17) (the parcel), and §4(a), p. 1127, before (24) (linearisation) and between (27) and (28)
(profile equality). -/
structure SaturationEntropyProfileConstraint (I : Set ℝ) (sStar : ℝ → ℝ) (sb : ℝ) : Prop where
  /-- The layer has at least one level. -/
  nonempty : I.Nonempty
  /-- The pressures in the layer form an interval. -/
  ordConnected : I.OrdConnected
  /-- The pressures in the layer are positive. -/
  subset_Ioi : I ⊆ Set.Ioi 0
  /-- At every level of the layer, the saturation entropy is the entropy of the parcel. -/
  saturationEntropy_eq : ∀ p ∈ I, sStar p = sb

end EarthScience
