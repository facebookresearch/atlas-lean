/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.RamificationInertia.UpperRamificationGroups

/-!
# Tests for the ramification groups in the upper numbering

`G^{φ(u)} = G_u` at integers, `G^{-1}`, `G^0`, the inclusion `G^w ≤ G^v` for `v ≤ w`, the formula
`ψ(v) = ∫_0^v (G^0 : G^w) dw` at `v = 0`, and `G^v = 1` for large `v` on a discrete valuation ring.
-/

open IsLocalRing Ideal

section Group

variable {B G : Type*} [CommRing B] [Group G] [MulSemiringAction G B] [Finite G] (P : Ideal B)

/-- At an integer `m`, `G^{φ(m)} = G_m`. -/
example (m : ℤ) : upperRamificationGroup G P (herbrandFunction G P m) = ramificationGroup G P m := by
  rw [upperRamificationGroup_herbrandFunction, Int.ceil_intCast]

/-- `G^{-1}` is the whole group and `G^0` is the inertia subgroup. -/
example : upperRamificationGroup G P (-1) = ⊤ ∧ upperRamificationGroup G P 0 = Ideal.inertia G P :=
  ⟨upperRamificationGroup_neg_one G P, by rw [upperRamificationGroup_zero, ramificationGroup_zero]⟩

/-- `G^1 ≤ G^0`. -/
example : upperRamificationGroup G P 1 ≤ upperRamificationGroup G P 0 :=
  upperRamificationGroup_antitone G P zero_le_one

/-- The formula (1.44) at `v = 0` reads `ψ(0) = 0`. -/
example : herbrandPsi G P 0 = 0 := by
  rw [herbrandPsi_eq_integral, intervalIntegral.integral_same]

end Group

section DVR

variable {B G : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Group G] [Finite G]
  [MulSemiringAction G B] [FaithfulSMul G B]

/-- For a faithful action on a discrete valuation ring, `G^v` is trivial for large `v` and each
`G^v` is normal. -/
example : (∃ v₀ : ℝ, ∀ v, v₀ ≤ v → upperRamificationGroup G (maximalIdeal B) v = ⊥) ∧
    ∀ v : ℝ, (upperRamificationGroup G (maximalIdeal B) v).Normal :=
  ⟨exists_upperRamificationGroup_eq_bot G, fun _ => inferInstance⟩

end DVR
