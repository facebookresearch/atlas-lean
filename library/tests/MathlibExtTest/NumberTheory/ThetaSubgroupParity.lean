/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThetaSubgroupParity
import Mathlib.Tactic

#print axioms MathlibExt.NumberTheory.theta_subgroup_parity

namespace ThetaSubgroupParityTest

open Matrix ModularGroup Subgroup
open scoped MatrixGroups

private theorem mem (g : SL(2, ℤ)) : g ∈ closure ({S, T ^ 2} : Set SL(2, ℤ)) ↔
    SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) g = 1 ∨
      SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) g =
        SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) S :=
  MathlibExt.NumberTheory.theta_subgroup_parity.1 g

-- `S` belongs (residue: the swap modulo two), and so does `S ^ 2 = -1` (residue: the identity).
example : S ∈ closure ({S, T ^ 2} : Set SL(2, ℤ)) := (mem S).mpr (Or.inr rfl)

example : S ^ 2 = -1 ∧ (-1 : SL(2, ℤ)) ∈ closure ({S, T ^ 2} : Set SL(2, ℤ)) :=
  ⟨by decide, (mem _).mpr (Or.inl (by decide))⟩

-- `T` and `S * T` represent the two other cosets, so they do not belong.
example : T ∉ closure ({S, T ^ 2} : Set SL(2, ℤ)) :=
  fun h => absurd ((mem T).mp h) (by decide)

example : S * T ∉ closure ({S, T ^ 2} : Set SL(2, ℤ)) :=
  fun h => absurd ((mem _).mp h) (by decide)

example : (closure ({S, T ^ 2} : Set SL(2, ℤ))).index = 3 :=
  MathlibExt.NumberTheory.theta_subgroup_parity.2

end ThetaSubgroupParityTest
