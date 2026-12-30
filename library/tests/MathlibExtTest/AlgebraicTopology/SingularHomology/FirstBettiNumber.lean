/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import MathlibExt.AlgebraicTopology.SingularHomology.FirstBettiNumber
import MathlibExt.Topology.HomotopyGroups

/-!
# Tests for the first rational Betti number and the fundamental group
-/

open AlgebraicTopology

universe u

namespace MathlibExtTest.AlgebraicTopology.SingularHomology.FirstBettiNumber

/-- The first rational Betti number of a space in any universe. -/
private noncomputable abbrev b₁ (X : Type u) [TopologicalSpace X] : ℕ :=
  Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{u} ℚ) 1).obj
    (ModuleCat.of ℚ (ULift.{u} ℚ))).obj (TopCat.of X))

-- The first Betti number of a simply connected space vanishes.
example (X : Type u) [TopologicalSpace X] [Small.{0} X] [SimplyConnectedSpace X] : b₁ X = 0 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have : Subsingleton (Additive (Group.Abelianization (FundamentalGroup X x))) :=
    (Group.Abelianization.surjective_of (G := FundamentalGroup X x)).subsingleton
  rw [b₁, finrank_singularHomology_one X x, Module.finrank_zero_of_subsingleton]

-- The first Betti number of the circle is `1`, in the lowest universe.
example : b₁ Circle = 1 := by
  obtain ⟨e⟩ := MathlibExt.Topology.HomotopyGroupsWanted.Topology.pi1_circle_mulEquiv_int
  have e' : FundamentalGroup Circle 1 ≃* Multiplicative ℤ :=
    HomotopyGroup.pi1MulEquivFundamentalGroup.symm.trans e
  have e'' : Group.Abelianization (FundamentalGroup Circle 1) ≃* Multiplicative ℤ :=
    e'.abelianizationCongr.trans Group.Abelianization.equivOfComm.symm
  rw [b₁, finrank_singularHomology_one Circle 1, (AddEquiv.toIntLinearEquiv
    (MulEquiv.toAdditiveLeft e'')).finrank_eq, Module.finrank_self]

end MathlibExtTest.AlgebraicTopology.SingularHomology.FirstBettiNumber
