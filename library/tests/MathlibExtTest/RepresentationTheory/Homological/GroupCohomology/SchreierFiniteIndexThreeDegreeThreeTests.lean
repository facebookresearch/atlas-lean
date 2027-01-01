/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferDegreeThree
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
meta import Mathlib.Tactic.NormNum

/-!
# Degree-three Schreier transfer at index three

The kernel of the map to the lifted cyclic group of order three is proper and a right transversal
has three elements. With trivial integer coefficients, degree-three Schreier cochain transfer sends
the constant cochain two to a cochain whose value at (1, 1, 1) is six.
-/

open CategoryTheory groupCohomology
open scoped BigOperators

noncomputable section
set_option autoImplicit false

namespace SchreierFiniteIndexThreeDegreeThreeTests

private abbrev G := Multiplicative (ZMod 3)
private abbrev Q := ULift.{1} G

private abbrev liftHom : G →* Q where
  toFun := ULift.up
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma lift_surjective : Function.Surjective liftHom := fun q => ⟨q.down, rfl⟩
private abbrev H := liftHom.ker
private def T : H.RightTransversal := default

private instance : Fintype (T : Set G) :=
  @Fintype.ofFinite (T : Set G) (T.2.finite_right)

private def quotientCoordinate : Q ≃ ZMod 3 where
  toFun q := q.down.toAdd
  invFun x := ULift.up (Multiplicative.ofAdd x)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma transversal_card : Fintype.card (T : Set G) = 3 := by
  let e : (T : Set G) ≃ Q :=
    T.2.rightQuotientEquiv.symm |>.trans
      (QuotientGroup.quotientRightRelEquivQuotientLeftRel H) |>.trans
        (QuotientGroup.quotientKerEquivOfSurjective liftHom lift_surjective).toEquiv
  exact (Fintype.card_congr e).trans
    ((Fintype.card_congr quotientCoordinate).trans (by decide))

example : H ≠ ⊤ := by
  intro h
  let s : G := Multiplicative.ofAdd (1 : ZMod 3)
  have hs : s ∈ H := by rw [h]; trivial
  change ULift.up s = ULift.up (1 : G) at hs
  have he : s = 1 := congrArg ULift.down hs
  exact (by decide : s ≠ 1) he

example : Fintype.card (T : Set G) = 3 := transversal_card

private abbrev A : Rep ℤ G := Rep.trivial ℤ G ℤ

example : corestrictionCochainThree A T (fun _ => (2 : ℤ)) (1, 1, 1) = 6 := by
  rw [corestrictionCochainThree_apply]
  change (∑ t : (T : Set G), (Representation.trivial ℤ G ℤ (t : G)⁻¹) (2 : ℤ)) = (6 : ℤ)
  have hterm (t : (T : Set G)) :
      (Representation.trivial ℤ G ℤ (t : G)⁻¹) (2 : ℤ) = (2 : ℤ) :=
    Representation.trivial_apply ℤ (t : G)⁻¹ (2 : ℤ)
  calc
    _ = ∑ _t : (T : Set G), (2 : ℤ) := Finset.sum_congr rfl (fun t _ => hterm t)
    _ = Fintype.card (T : Set G) • (2 : ℤ) := by
      rw [Finset.sum_const, Finset.card_univ]
    _ = (3 : ℕ) • (2 : ℤ) := congrArg (fun n : ℕ => n • (2 : ℤ)) transversal_card
    _ = (6 : ℤ) := by decide

end SchreierFiniteIndexThreeDegreeThreeTests
