/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.EnvyFreePricingUnitDemandHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# The instance map and NP-hardness of ENVY-FREE PRICING
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete EnvyFreePricingUnitDemand
open Cslib.Complexity

example : PolyManyOneRed Cslib.CookLevin.satDec envyFreePricingDec :=
  satDec_polyManyOneRed_envyFreePricing

example : NPHard envyFreePricingDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_envyFreePricing

-- One chord and `K = 1`: a vertex consumer, a neighbourhood consumer and the bound `3 - 1`.
example : toPricing ([(0, 1)], 1) = (1, [[2], [1]], 2) := by decide

-- Two crossing chords: each neighbourhood consumer values both items.
example : toPricing ([(0, 2), (1, 3)], 1) = (2, [[2, 0], [0, 2], [1, 1], [1, 1]], 5) := by decide

-- Two nested chords do not cross: each neighbourhood consumer values only its own item.
example : toPricing ([(0, 3), (1, 2)], 2) = (2, [[2, 0], [0, 2], [1, 0], [0, 1]], 4) := by decide

-- A chord written backwards, a shared endpoint, or the bound `0` gives the malformed instance.
example : toPricing ([(2, 1)], 1) = (1, [[]], 0) := by decide

example : toPricing ([(0, 1), (1, 2)], 1) = (1, [[]], 0) := by decide

example : toPricing ([(0, 1)], 0) = (1, [[]], 0) := by decide

example : envyFreePricingDec (bitEncode ((1, [[]], 0) : EnvyFreePricingInstance)) = false := by
  simp [envyFreePricingDec, bitDecode_bitEncode, WellFormed]
