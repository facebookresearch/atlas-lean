/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicPairDerived.PairReduction

/-!
# A commutator and a product of two differences
-/

open MathlibExt.GroupTheory.CyclicPairDerived
open scoped commutatorElement

variable {G R : Type} [Group G] [Ring R] {ρ : G →* R}

example (q : Reduced ρ) (a b x y : G) :
    diff ρ ⁅⁅a, b⁆, ⁅x, y⁆⁆ = diff ρ ⁅a, b⁆ * diff ρ ⁅x, y⁆ -
      diff ρ ⁅x, y⁆ * diff ρ ⁅a, b⁆ :=
  q.bracket ⟨a, b, rfl⟩ ⟨x, y, rfl⟩

example (q : Quadratic ρ) (h : SquareZero ρ) (a b x : G) :
    (2 : ℤ) • (diff ρ ⁅a, b⁆ * diff ρ ⁅a, x⁆ * diff ρ ⁅a, b⁆) = 0 :=
  twice_triple q h ⟨a, b, rfl⟩ ⟨a, x, rfl⟩
