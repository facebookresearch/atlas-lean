/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Verify

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse
open MetaMathlibExt.BitstringEncoding

-- An invalid encoding cannot have an accepting witness, even at length zero.
example : ∃ v : List Bool × List Bool → Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    ∀ x, bitDecode (α := OrientalHouseInstance) x = none → v (x, []) = false := by
  obtain ⟨p, v, hv, spec⟩ := mem_NP
  refine ⟨v, hv, fun x hx => ?_⟩
  by_contra! h
  have yes := (spec x).mpr ⟨[], Nat.zero_le _, by simpa using h⟩
  simp [orientalHouseDec, hx] at yes
