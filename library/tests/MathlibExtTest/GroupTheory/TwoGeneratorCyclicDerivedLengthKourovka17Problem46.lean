/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TwoGeneratorCyclicDerivedLengthKourovka17Problem46
import Mathlib.GroupTheory.SpecificGroups.Quaternion

namespace MathlibExtTest.GroupTheory.TwoGeneratorCyclicDerivedLengthKourovka17Problem46

open MathlibExt.GroupTheory.TwoGeneratorCyclicDerivedLengthKourovka17Problem46Wanted
open scoped commutatorElement

-- The bound applies to the prime `2`.
example (G : Type) [Group G] [Finite G] (hG : IsPGroup 2 G)
    (h : ∀ x y : G, IsCyclic ↥⁅Subgroup.closure {x, y}, Subgroup.closure {x, y}⁆) :
    Subgroup.derivedSeries G 4 = ⊥ :=
  twoGeneratorCyclicDerivedLengthAtMostFour_holds 2 G Nat.prime_two hG h

-- A finite `p`-group whose derived length is larger than `4` has a 2-generator subgroup whose
-- derived subgroup is not cyclic.
example (p : ℕ) (hp : p.Prime) (G : Type) [Group G] [Finite G] (hG : IsPGroup p G)
    (h : Subgroup.derivedSeries G 4 ≠ ⊥) :
    ∃ x y : G, ¬ IsCyclic ↥⁅Subgroup.closure {x, y}, Subgroup.closure {x, y}⁆ := by
  by_contra! hcon
  exact h (twoGeneratorCyclicDerivedLengthAtMostFour_holds p G hp hG hcon)

-- The hypotheses hold for a nonabelian group, the quaternion group of order `8`.
example : IsPGroup 2 (QuaternionGroup 2) ∧
    (∀ x y : QuaternionGroup 2,
      IsCyclic ↥⁅Subgroup.closure {x, y}, Subgroup.closure {x, y}⁆) ∧
    ∃ x y : QuaternionGroup 2, x * y ≠ y * x := by
  refine ⟨IsPGroup.of_card (n := 3) (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; rfl),
    fun x y ↦ ?_, .a 1, .xa 0, by decide⟩
  have key : ∀ g h : QuaternionGroup 2, ⁅g, h⁆ = 1 ∨ ⁅g, h⁆ = .a 2 := by decide
  refine Subgroup.isCyclic_of_le (H' := Subgroup.zpowers (.a 2 : QuaternionGroup 2)) ?_
  rw [Subgroup.commutator_le]
  intro g _ h _
  rcases key g h with h1 | h1 <;> rw [h1]
  · exact one_mem _
  · exact Subgroup.mem_zpowers _

end MathlibExtTest.GroupTheory.TwoGeneratorCyclicDerivedLengthKourovka17Problem46
