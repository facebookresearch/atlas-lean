/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.SuperAlgebra.Grading
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Tactic.NormNum

/-! Tests of parity primitives, native eigenspaces, independent splitting data,
and the characteristic-two boundary. The swapping involution is deliberately
not a supercommutative parity structure. -/

noncomputable section

namespace MathlibExtTest.SuperCommAlgebra

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by decide)

def swapParity : (ℚ × ℚ) →ₐ[ℚ] (ℚ × ℚ) where
  toFun := Prod.swap
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

@[simp]
lemma swapParity_apply (x : ℚ × ℚ) : swapParity x = (x.2, x.1) := rfl

lemma swapParity_involutive : Function.Involutive swapParity := fun x ↦ by cases x; rfl

local instance : GradedAlgebra swapParity.parityPiece :=
  swapParity.parityPieceGrading swapParity_involutive

example : swapParity.parityPiece 0 =
    Module.End.eigenspace swapParity.toLinearMap 1 := rfl

example : (4, 4) ∈ swapParity.parityPiece 0 :=
  (swapParity.mem_parityPiece_zero _).mpr rfl

example : (-2, 2) ∈ swapParity.parityPiece 1 := by
  rw [swapParity.mem_parityPiece_one]
  norm_num

example : Module.End.evenAverage swapParity.toLinearMap (2, 6) = (4, 4) := by
  ext <;> norm_num [Module.End.evenAverage, invOf_eq_inv]

example : Module.End.oddAverage swapParity.toLinearMap (2, 6) = (-2, 2) := by
  ext <;> norm_num [Module.End.oddAverage, invOf_eq_inv]

example : Module.End.evenAverage swapParity.toLinearMap (2, 6) +
    Module.End.oddAverage swapParity.toLinearMap (2, 6) = (2, 6) :=
  Module.End.evenAverage_add_oddAverage _ _

example : Module.End.evenAverage swapParity.toLinearMap (2, 6) ∈
    Module.End.eigenspace swapParity.toLinearMap 1 :=
  Module.End.evenAverage_mem _ swapParity_involutive _

example : Module.End.oddAverage swapParity.toLinearMap (2, 6) ∈
    Module.End.eigenspace swapParity.toLinearMap (-1) :=
  Module.End.oddAverage_mem _ swapParity_involutive _

example : Module.End.evenAverage swapParity.toLinearMap (4, 4) = (4, 4) :=
  Module.End.evenAverage_of_fixed _ rfl

example : Module.End.oddAverage swapParity.toLinearMap (4, 4) = 0 :=
  Module.End.oddAverage_of_fixed _ rfl

example : Module.End.evenAverage swapParity.toLinearMap (-2, 2) = 0 :=
  Module.End.evenAverage_of_negated _ (by norm_num)

example : Module.End.oddAverage swapParity.toLinearMap (-2, 2) = (-2, 2) :=
  Module.End.oddAverage_of_negated _ (by norm_num)

example : GradedAlgebra.proj swapParity.parityPiece 0 (2, 6) = (4, 4) := by
  rw [swapParity.parity_proj_zero_formula]
  ext <;> norm_num [invOf_eq_inv]

example : GradedAlgebra.proj swapParity.parityPiece 1 (2, 6) = (-2, 2) := by
  rw [swapParity.parity_proj_one_formula]
  ext <;> norm_num [invOf_eq_inv]

example : swapParity (GradedAlgebra.proj swapParity.parityPiece 1 (2, 6)) =
    -(GradedAlgebra.proj swapParity.parityPiece 1 (2, 6)) := by
  simpa using swapParity.parity_apply_proj 1 (2, 6)

example : swapParity (2, 6) = GradedAlgebra.proj swapParity.parityPiece 0 (2, 6) -
    GradedAlgebra.proj swapParity.parityPiece 1 (2, 6) :=
  swapParity.parity_eq_proj_sub _

example (i : ZMod 2) : i = 0 ∨ i = 1 := ZMod.eq_zero_or_one i

example : swapParity (-2, 2) = (-1 : ℤˣ) ^ (1 : ZMod 2) • (-2, 2) :=
  swapParity.apply_of_mem_parityPiece (by
    rw [swapParity.mem_parityPiece_one]
    norm_num)

example : Module.End.evenAverage swapParity.toLinearMap (2, 6) =
    (⅟ (2 : ℚ)) • ((2, 6) + swapParity (2, 6)) :=
  Module.End.evenAverage_apply _ _

example : Module.End.oddAverage swapParity.toLinearMap (2, 6) =
    (⅟ (2 : ℚ)) • ((2, 6) - swapParity (2, 6)) :=
  Module.End.oddAverage_apply _ _

example : GradedAlgebra.proj swapParity.parityPiece 0 (2, 6) +
    GradedAlgebra.proj swapParity.parityPiece 1 (2, 6) = (2, 6) :=
  GradedAlgebra.proj_zero_add_proj_one _ _

def scalarParity : SuperCommAlgebra ℚ ℚ := SuperCommAlgebra.ofCommRing ℚ ℚ

def diagonal : scalarParity.parity.parityPiece →ₐᵍ[ℚ] swapParity.parityPiece :=
  AlgHom.toParityGradedHom scalarParity.parity swapParity (Algebra.ofId ℚ (ℚ × ℚ))
    (fun _ ↦ rfl)

example : diagonal 7 = (7, 7) := rfl

example : diagonal.toAlgHom = Algebra.ofId ℚ (ℚ × ℚ) :=
  AlgHom.toParityGradedHom_toAlgHom _ _ _ _

example : diagonal (scalarParity.parity 7) = swapParity (diagonal 7) :=
  diagonal.map_parity 7

example : (7, 7) ∈ swapParity.parityPiece 0 :=
  AlgHom.map_mem_parityPiece scalarParity.parity swapParity diagonal.toAlgHom
    (fun _ ↦ rfl) ((scalarParity.parity.mem_parityPiece_zero 7).mpr rfl)

example : scalarParity.parity 3 = 3 := rfl

example : (3 : ℚ) * 7 = (-1 : ℤˣ) ^ ((0 : ZMod 2) * 0) • ((7 : ℚ) * 3) :=
  scalarParity.mul_comm_of_mem
    ((scalarParity.parity.mem_parityPiece_zero _).mpr rfl)
    ((scalarParity.parity.mem_parityPiece_zero _).mpr rfl)

example {x : ℚ} (hx : scalarParity.parity x = -x) : x * x = 0 := by
  apply scalarParity.odd_sq_eq_zero (fun z hz ↦ ?_) hx
  have h := congrArg (fun y : ℚ ↦ (⅟ (2 : ℚ)) • y) hz
  simpa only [smul_smul, invOf_mul_self, one_smul, smul_zero] using h

example {x : ℚ} (he : scalarParity.parity x = x) (ho : scalarParity.parity x = -x) :
    x = 0 := by
  apply scalarParity.eq_zero_of_fixed_of_negated (fun z hz ↦ ?_) he ho
  have h := congrArg (fun y : ℚ ↦ (⅟ (2 : ℚ)) • y) hz
  simpa only [smul_smul, invOf_mul_self, one_smul, smul_zero] using h

example : (SuperCommAlgebra.ofCommRing (ZMod 2) (ZMod 2)).parity 1 = -(1 : ZMod 2) := rfl

example : (1 : ZMod 2) * 1 ≠ 0 := by decide

example : ¬ Nonempty (GradedAlgebra (AlgHom.id (ZMod 2) (ZMod 2)).parityPiece) := by
  rintro ⟨grading⟩
  let := grading
  have h : (1 : ZMod 2) = 0 :=
    (AlgHom.id (ZMod 2) (ZMod 2)).cancel_two_of_gradedAlgebra 1 (by
      rw [show (2 : ZMod 2) = 0 from rfl, zero_smul])
  exact one_ne_zero h

-- A supplied eigenspace grading in characteristic two forces the entire
-- carrier to be zero; this replaces the former zero-algebra constructor test.
example {A : Type*} [Ring A] [Algebra (ZMod 2) A]
    (p : A →ₐ[ZMod 2] A) [GradedAlgebra p.parityPiece] : Subsingleton A := by
  refine ⟨fun x y ↦ ?_⟩
  have hx : x = 0 := p.cancel_two_of_gradedAlgebra x (by
    rw [show (2 : ZMod 2) = 0 from rfl, zero_smul])
  have hy : y = 0 := p.cancel_two_of_gradedAlgebra y (by
    rw [show (2 : ZMod 2) = 0 from rfl, zero_smul])
  rw [hx, hy]

example : GradedAlgebra.gradeInvolution swapParity.parityPiece = swapParity :=
  swapParity.gradeInvolution_parityPiece

end MathlibExtTest.SuperCommAlgebra
