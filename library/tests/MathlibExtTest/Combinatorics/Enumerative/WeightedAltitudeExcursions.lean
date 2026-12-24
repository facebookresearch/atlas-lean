/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WeightedAltitudeExcursions
import Mathlib.Algebra.BigOperators.Fin

/-! # Tests for weighted altitude excursions -/

namespace MetaMathlibExt.Tests.WeightedAltitudeExcursions

open MetaMathlibExt.ULDMotzkin MetaMathlibExt.MotzkinExcursion
open scoped NNReal

private abbrev S := ULDMotzkinStep 1 (fun _ => 1) 1 (fun _ => 1)

private def up : S := Sum.inl ⟨0, 0⟩
private def level : S := Sum.inr (Sum.inl 0)
private def down : S := Sum.inr (Sum.inr ⟨0, 0⟩)

/-- A rise, a level step and a fall. -/
private def hump : Fin 3 → S := ![up, level, down]

private theorem hump_isMotzkinPath :
    IsMotzkinPath 1 (fun _ => 1) 1 (fun _ => 1) le_rfl 3 hump := by
  decide

-- Above the floor 2 the altitudes are 2, 3, 3, 2.
example : altitude 2 hump = ![2, 3, 3, 2] := by decide

-- The hump stays below the ceiling 4 above the floor 2, but not below 3.
example : IsBelowCeiling 2 4 hump := by decide
example : ¬ IsBelowCeiling 2 3 hump := by decide

-- No sequence stays below a ceiling at the floor itself.
example : ¬ IsBelowCeiling 2 2 hump := by decide

-- The weight uses the departure altitudes 2, 3, 3: a rise from 2, a level step at 3, a fall from 3.
example (a b c : ℕ → ℝ≥0) : weight 2 a b c ⟨hump, hump_isMotzkinPath⟩ = a 2 * c 3 * b 3 := by
  simp only [weight, Fin.prod_univ_three]
  have h0 : (altitude 2 hump (Fin.castSucc 0)).toNat = 2 := by decide
  have h1 : (altitude 2 hump (Fin.castSucc 1)).toNat = 3 := by decide
  have h2 : (altitude 2 hump (Fin.castSucc 2)).toNat = 3 := by decide
  rw [h0, h1, h2]
  rfl

-- The excursion of length zero has weight one.
example (m : ℕ) (a b c : ℕ → ℝ≥0) :
    weight m a b c ⟨Fin.elim0, by decide⟩ = 1 := by
  simp [weight]

-- A sequence that starts with a fall goes below the floor, so it is no excursion.
example : ¬ IsMotzkinPath 1 (fun _ => 1) 1 (fun _ => 1) le_rfl 2 ![down, up] := by decide

-- Of the four excursions of length three, all stay below the ceiling 2 above the floor 0, and
-- only the excursion of three level steps stays below the ceiling 1.
example : (Finset.univ.filter fun p : ULDMotzkinPath 1 (fun _ => 1) 1 (fun _ => 1) le_rfl 3 =>
    IsBelowCeiling 0 2 p.1).card = 4 := by decide
example : (Finset.univ.filter fun p : ULDMotzkinPath 1 (fun _ => 1) 1 (fun _ => 1) le_rfl 3 =>
    IsBelowCeiling 0 1 p.1).card = 1 := by decide

end MetaMathlibExt.Tests.WeightedAltitudeExcursions
