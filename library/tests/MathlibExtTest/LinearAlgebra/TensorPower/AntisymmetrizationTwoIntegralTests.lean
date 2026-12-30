/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorPower.AntisymmetrizationTwo
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.NormNum

/-!
# Integral coordinates of two-vector antisymmetrization

The independent integer vectors (1,0) and (0,1) give two nonzero, distinct tensor words.
Their coordinate maps read the actual signed exterior lift as 1 at (0,1) and −1 at (1,0).
The unsigned sum is a separate control; neither the vectors nor the readers use an inverse.
-/

noncomputable section
open scoped TensorProduct

namespace MathlibExtTest.AntisymmetrizationTwoIntegral

private abbrev V := Fin 2 → ℤ
private def x : V := fun i => if i = 0 then 1 else 0
private def y : V := fun i => if i = 1 then 1 else 0
private def xy : Fin 2 → V := Fin.cons x (fun _ : Fin 1 => y)
private def yx : Fin 2 → V := Fin.cons y (fun _ : Fin 1 => x)
private def firstWord : TensorPower ℤ 2 V := PiTensorProduct.tprod ℤ xy
private def secondWord : TensorPower ℤ 2 V := PiTensorProduct.tprod ℤ yx

private def coordinateMultilinear (i j : Fin 2) : (Fin 2 → V) →ₘₗ[ℤ] ℤ :=
  MultilinearMap.mk' (fun v : Fin 2 → V => v 0 i * v 1 j)
    (by
      intro v p a b
      fin_cases p <;> simp [Function.update, Pi.add_apply, add_mul, mul_add])
    (by
      intro v p c a
      fin_cases p <;> simp [Function.update, Pi.smul_apply, smul_eq_mul] <;> ring)

private def coordinate (i j : Fin 2) : TensorPower ℤ 2 V →ₗ[ℤ] ℤ :=
  PiTensorProduct.lift (coordinateMultilinear i j)

private lemma coordinate_tprod (i j : Fin 2) (v : Fin 2 → V) :
    coordinate i j (PiTensorProduct.tprod ℤ v) = v 0 i * v 1 j := by
  rw [coordinate, PiTensorProduct.lift.tprod]
  rfl

private lemma first_coordinates :
    coordinate 0 1 firstWord = 1 ∧ coordinate 1 0 firstWord = 0 := by
  simp [firstWord, coordinate_tprod, xy, x, y]

private lemma second_coordinates :
    coordinate 0 1 secondWord = 0 ∧ coordinate 1 0 secondWord = 1 := by
  simp [secondWord, coordinate_tprod, yx, x, y]

private def wedge : ⋀[ℤ]^2 V := exteriorPower.ιMulti ℤ 2 xy
private def signedWord : TensorPower ℤ 2 V := exteriorPower.toTensorPower ℤ V 2 wedge

private lemma actual_signed_formula : signedWord = firstWord - secondWord :=
  TensorPower.exteriorAntisymmetrization_two ℤ V x y

private lemma signed_coordinates :
    coordinate 0 1 signedWord = 1 ∧ coordinate 1 0 signedWord = -1 := by
  rw [actual_signed_formula]
  constructor
  · rw [(coordinate 0 1).map_sub, first_coordinates.1, second_coordinates.1]
    norm_num
  · rw [(coordinate 1 0).map_sub, first_coordinates.2, second_coordinates.2]
    norm_num

example : x ≠ y ∧ x ≠ 0 ∧ y ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hv := congrArg (fun v : V => v 0) h
    norm_num [x, y] at hv
  · intro h
    have hv := congrArg (fun v : V => v 0) h
    norm_num [x] at hv
  · intro h
    have hv := congrArg (fun v : V => v 1) h
    norm_num [y] at hv

example : coordinate 0 1 firstWord = 1 ∧ coordinate 1 0 firstWord = 0 ∧
    coordinate 0 1 secondWord = 0 ∧ coordinate 1 0 secondWord = 1 :=
  ⟨first_coordinates.1, first_coordinates.2, second_coordinates.1, second_coordinates.2⟩

example : signedWord = firstWord - secondWord := actual_signed_formula

example : coordinate 0 1 signedWord = 1 ∧ coordinate 1 0 signedWord = -1 ∧
    signedWord ≠ 0 ∧ wedge ≠ 0 := by
  have hs : signedWord ≠ 0 := by
    intro h
    have hv := signed_coordinates.1
    rw [h, (coordinate 0 1).map_zero] at hv
    norm_num at hv
  refine ⟨signed_coordinates.1, signed_coordinates.2, hs, ?_⟩
  intro h
  apply hs
  change exteriorPower.toTensorPower ℤ V 2 wedge = 0
  rw [h, map_zero]

example : signedWord ≠ firstWord + secondWord := by
  intro h
  have hv := congrArg (coordinate 1 0) h
  rw [signed_coordinates.2, (coordinate 1 0).map_add,
    first_coordinates.2, second_coordinates.2] at hv
  norm_num at hv

end MathlibExtTest.AntisymmetrizationTwoIntegral
