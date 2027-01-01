/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent

/-!
# The commutator bound in the quotient by the center
-/

@[expose] public section

open scoped commutatorElement

namespace HeinekenWitness

/-- A fourfold commutator of elements of a class-four group's central quotient is trivial. -/
theorem fourfold_quotient {P : Type*} [Group P] [Group.IsNilpotent P]
    (hc : Group.nilpotencyClass P = 4) (a b c d : P ⧸ Subgroup.center P) :
    ⁅⁅⁅a, b⁆, c⁆, d⁆ = 1 := by
  have hn : Group.nilpotencyClass (P ⧸ Subgroup.center P) ≤ 3 := by
    rw [Group.nilpotencyClass_quotient_center, hc]
  have hbot := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hn
  have hm : ⁅⁅⁅a, b⁆, c⁆, d⁆ ∈ (⊤ : Subgroup (P ⧸ Subgroup.center P)).lowerCentralSeries 3 :=
    Subgroup.commutator_mem_commutator (Subgroup.commutator_mem_commutator
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
      (Subgroup.mem_top c)) (Subgroup.mem_top d)
  rwa [hbot, Subgroup.mem_bot] at hm

end HeinekenWitness
