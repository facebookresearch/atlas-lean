/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitOpenShopPrecedenceMakespanHardness

/-!
# Tests for SAT reducing to the unit-time open shop with precedence
-/

open MetaMathlibExt.Complexity.NPComplete.UnitOpenShopPrecedenceMakespan
open MetaMathlibExt.BitstringEncoding
open Cslib.CookLevin

/-- The six jobs keep the arc, visit both machines, and have six ticks. -/
example : shop ([1, 1, 1, 1, 1, 1], 2, [(0, 4)], 3) =
    (2, List.replicate 6 [1, 1], [(0, 4)], 6) := by decide

/-- An oversized machine count does not generate an exponentially long row. -/
example : shop ([1], 1000, [], 3) = (1000, [[1]], [], 1) := by decide

/-- The zero-processor rejection case stays malformed in the shop. -/
example : unitOpenShopPrecedenceMakespanDec (bitEncode (shop ([1], 0, [], 1))) = false := by
  simp [unitOpenShopPrecedenceMakespanDec, shop,
    MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan.WellFormed]

/-- One reduction accepts the empty formula but rejects a formula with an empty clause
and the malformed empty string. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    unitOpenShopPrecedenceMakespanDec (f (encodeCNF [])) = true ∧
    unitOpenShopPrecedenceMakespanDec (f (encodeCNF [[]])) = false ∧
    unitOpenShopPrecedenceMakespanDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_unitOpenShopPrecedenceMakespan
  have hy : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
  have hn : encodeCNF [[]] ∉ SATLang := by
    rintro ⟨φ, h, v, hv⟩
    obtain rfl := encodeCNF_injective h
    simpa using hv [] (by simp)
  have hm : [] ∉ SATLang := by
    rintro ⟨φ, h, _⟩
    simp [encodeCNF] at h
  refine ⟨f, hf, ?_⟩
  simp [← he, satDec, hy, hn, hm]
