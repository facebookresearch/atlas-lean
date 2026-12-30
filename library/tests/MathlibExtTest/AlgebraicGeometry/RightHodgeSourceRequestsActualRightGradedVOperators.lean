/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RightHodgeSourceRequestsActualGradedEulerLocalNilpotence
import MathlibExt.AlgebraicGeometry.RightHodgeSourceRequestsActualNearbyEulerComposition
import MathlibExt.AlgebraicGeometry.RightHodgeSourceRequestsActualRightGradedVOperators
import MathlibExt.AlgebraicGeometry.RightHodgeSourceRequestsActualVanishingEulerComposition

/-!
# Tests for the graded operators of a rational V-filtration

The values of the constructed operators on the class of a section, their uniqueness among all
graded operators, and the Euler identities and local nilpotence applied to them.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace MathlibExtTest.AlgebraicGeometry.RightHodgeSourceRequestsActualRightGradedVOperators

open CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.DifferentialOperatorScalars (scalarFinite)
open MathlibExt.AlgebraicGeometry.RightDifferentialModules
open MathlibExt.AlgebraicGeometry.RightCoordinateDifferentials
open MathlibExt.AlgebraicGeometry.RightHodgeSourceRequestsActualVanishingEulerComposition
open MathlibExt.AlgebraicGeometry.RightVFiltrationModels
open WantedExt.AlgebraicGeometry.RightHodgeSourceRequests

variable (k : Type) [CommRing k] [Algebra ℚ k] (M : Type) [TopologicalSpace M]
  (O : (Opens M)ᵒᵖ ⥤ CommAlgCat.{0} k)
  [HasSheafify (Opens.grothendieckTopology M) RingCat.{0}]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]
  (C : CoordinateDerivation k M O) (N : RightModule k M O)
  (V : RationalVFiltration k M O C N)

omit [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}] in
/-- The right Euler operator preserves the V-filtration. -/
theorem rightEuler_mem (a : ℚ) (U : Opens M) (s : N.val.obj (op U))
    (hs : s ∈ (V.term a).toSubmodule.obj (op U)) :
    rightEuler k M O C N U (algebraMap ℚ k a) s ∈ (V.term a).toSubmodule.obj (op U) := by
  let f := algebraMap k (O.obj (op U)) (algebraMap ℚ k a)
  have h₁ := V.coordinateAction (a - 1) U _ (V.partialAction a U s hs)
  rw [sub_add_cancel, ← right_partial_coordinate] at h₁
  have h₂ := ((V.term a).toSubmodule.obj (op U)).smul_mem (coefficientValue k M O U f) hs
  have h₃ : rightAct k M O N U (scalarFinite k M O U f) s ∈ (V.term a).toSubmodule.obj (op U) :=
    Set.mem_of_eq_of_mem (congrArg (· • s) (rightScalar_value k M O U f)).symm h₂
  refine Set.mem_of_eq_of_mem ?_ (add_mem h₁ h₃)
  simp only [rightEuler, eulerFinite, rightAct, rightOperatorValue, MulOpposite.op_add, map_add,
    add_smul, f]

/-- The class of `s` in `grV^a`. -/
noncomputable abbrev classOf (a : ℚ) {U : Opens M} (s : N.val.obj (op U))
    (hs : s ∈ (V.term a).toSubmodule.obj (op U)) : (gradedV k M O C N V a).val.obj (op U) :=
  ((gradedProjection k M O C N V a).val.app (op U)).hom ⟨s, hs⟩

-- `∂` lowers the index by one and sends the class of `s` to the class of `s∂`.
example (a : ℚ) (U : Opens M) (s : N.val.obj (op U))
    (hs : s ∈ (V.term a).toSubmodule.obj (op U)) :
    (((actual_right_graded_v_operators k M O C N V).partialMap a).val.app (op U)).hom
        (classOf k M O C N V a s hs) =
      classOf k M O C N V (a - 1) (rightPartial k M O C N U s) (V.partialAction a U s hs) :=
  (actual_right_graded_v_operators k M O C N V).partial_normal a U _ _ rfl

-- `t` raises the index by one and sends the class of `s` to the class of `st`.
example (a : ℚ) (U : Opens M) (s : N.val.obj (op U))
    (hs : s ∈ (V.term a).toSubmodule.obj (op U)) :
    (((actual_right_graded_v_operators k M O C N V).coordinateMap a).val.app (op U)).hom
        (classOf k M O C N V a s hs) =
      classOf k M O C N V (a + 1) (rightCoordinate k M O C N U s) (V.coordinateAction a U s hs) :=
  (actual_right_graded_v_operators k M O C N V).coordinate_normal a U _ _ rfl

-- The Euler operator keeps the index and sends the class of `s` to the class of `s(∂t + a)`.
example (a : ℚ) (U : Opens M) (s : N.val.obj (op U))
    (hs : s ∈ (V.term a).toSubmodule.obj (op U)) :
    (((actual_right_graded_v_operators k M O C N V).eulerMap a).asHom.val.app (op U)).hom
        (classOf k M O C N V a s hs) =
      classOf k M O C N V a (rightEuler k M O C N U (algebraMap ℚ k a) s)
        (rightEuler_mem k M O C N V a U s hs) :=
  (actual_right_graded_v_operators k M O C N V).euler_normal a U _ _ rfl

-- The values on section lifts determine all three families.
example (A : GradedVOperators k M O C N V) :
    A = actual_right_graded_v_operators k M O C N V := by
  have (a : ℚ) : Epi (gradedProjection k M O C N V a) := Limits.coequalizer.π_epi
  let B := actual_right_graded_v_operators k M O C N V
  have hp : A.partialMap = B.partialMap := by
    funext a
    refine (cancel_epi (gradedProjection k M O C N V a)).mp ?_
    ext U s
    exact (A.partial_normal a U.unop s ⟨_, V.partialAction a U.unop _ s.property⟩ rfl).trans
      (B.partial_normal a U.unop s _ rfl).symm
  have ht : A.coordinateMap = B.coordinateMap := by
    funext a
    refine (cancel_epi (gradedProjection k M O C N V a)).mp ?_
    ext U s
    exact (A.coordinate_normal a U.unop s ⟨_, V.coordinateAction a U.unop _ s.property⟩ rfl).trans
      (B.coordinate_normal a U.unop s _ rfl).symm
  have he : A.eulerMap = B.eulerMap := by
    funext a
    refine End.ext ((cancel_epi (gradedProjection k M O C N V a)).mp ?_)
    ext U s
    exact (A.euler_normal a U.unop s
      ⟨_, rightEuler_mem k M O C N V a U.unop _ s.property⟩ rfl).trans
      (B.euler_normal a U.unop s _ rfl).symm
  cases A
  subst hp ht he
  rfl

-- The composition theorems hold for the constructed operators.
example : nearbyNilpotent k M O C N V (actual_right_graded_v_operators k M O C N V) =
    (actual_right_graded_v_operators k M O C N V).eulerMap 0 :=
  actual_nearby_euler_composition k M O C N V _

example : vanishingNilpotent k M O C N V (actual_right_graded_v_operators k M O C N V) =
    (actual_right_graded_v_operators k M O C N V).eulerMap (-1) :=
  actual_vanishing_euler_composition k M O C N V _

-- The constructed Euler operators are locally nilpotent.
example (a : ℚ) (x : M) :
    ∃ U : Opens M, x ∈ U ∧ ∃ r : ℕ, 0 < r ∧
      ∀ (W : Opens M), W ≤ U → ∀ s : (gradedV k M O C N V a).val.obj (op W),
        ((((actual_right_graded_v_operators k M O C N V).eulerMap a).asHom.val.app
          (op W)).hom)^[r] s = 0 :=
  actual_graded_euler_local_nilpotence k M O C N V _ a x

end MathlibExtTest.AlgebraicGeometry.RightHodgeSourceRequestsActualRightGradedVOperators
