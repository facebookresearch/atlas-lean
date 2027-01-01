/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.AnnihilatorQuotient

/-!
# Annihilator bounds for a common scalar quotient

The annihilator of a product of three modules lies in the annihilator of each factor.
These bounds supply the descended scalar actions in finite-projective tensor comparisons.
-/

@[expose] public section

namespace ModuleCat

universe u v
variable (R : Type u) [Ring R] (P J U : ModuleCat.{v} R)

/-- The common product annihilator annihilates its first factor, over any ring `R`. -/
theorem annihilator_tuple_le_left :
    Module.annihilator R (P × J × U) ≤ Module.annihilator R P := by
  rw [annihilator_tuple R P J U]
  exact inf_le_left.trans inf_le_left

/-- The common product annihilator annihilates its middle factor, over any ring `R`. -/
theorem annihilator_tuple_le_middle :
    Module.annihilator R (P × J × U) ≤ Module.annihilator R J := by
  rw [annihilator_tuple R P J U]
  exact inf_le_left.trans inf_le_right

/-- The common product annihilator annihilates its last factor, over any ring `R`. -/
theorem annihilator_tuple_le_right :
    Module.annihilator R (P × J × U) ≤ Module.annihilator R U := by
  rw [annihilator_tuple R P J U]
  exact inf_le_right

end ModuleCat
