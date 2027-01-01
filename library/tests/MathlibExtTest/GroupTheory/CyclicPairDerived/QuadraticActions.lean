/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicPairDerived.QuadraticActions

/-!
# Tests for quadratic conjugation actions
-/

open MathlibExt.GroupTheory.CyclicPairDerived
open scoped commutatorElement IsMulCommutative

example (f : AddMonoid.End (ZMod 4 × ZMod 2))
    (h : ∀ a, ∃ n : ℤ, f a = n • a) :
    ∃ n : ℤ, f (1, 0) = n • ((1, 0) : ZMod 4 × ZMod 2) ∧
      f (0, 1) = n • ((0, 1) : ZMod 4 × ZMod 2) := by
  obtain ⟨n, hn⟩ := scalar_of_pointwise f h
  exact ⟨n, hn _, hn _⟩

variable {G : Type} [Group G] [Finite G]
    (h : ∀ x y : G, IsCyclic (⁅Subgroup.closure {x, y}, Subgroup.closure {x, y}⁆ :
      Subgroup G)) (A : Subgroup G) [A.Normal] [IsMulCommutative A]

include h in
example (x : G) :
    ∃ r : ℤ, action A x + r • action A x⁻¹ = 1 + r • (1 : AddMonoid.End (Additive A)) :=
  Quadratic.trace (action_scalar (pairPowers_of_cyclic h) A) x

include h in
example (x y : G) :
    ∃ k : ℤ, action A y * action A y * (action A ⁅y⁻¹, x⁻¹⁆ - 1) =
      k • (action A ⁅y⁻¹, x⁻¹⁆ - 1) :=
  commutator_square (pairPowers_of_cyclic h) A y x
