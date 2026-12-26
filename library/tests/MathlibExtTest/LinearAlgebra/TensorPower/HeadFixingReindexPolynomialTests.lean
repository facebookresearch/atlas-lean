/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorPower.HeadFixingAction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A polynomial readout for a head-fixed tensor permutation

Use the rational polynomial algebra in one variable X. Swapping the two
tail factors of the word X ⊗ 1 ⊗ (X + 1) leaves X in its first position.
Evaluating the three slots at 1, 0, 1, respectively, reads the resulting
word as 1 and a word with its head moved as 0.
-/

noncomputable section

open scoped BigOperators TensorProduct
open MathlibExt.GroupTheory.SchurWeylWanted.RepresentationTheory (symAction)

namespace MathlibExtTest.HeadFixingReindexPolynomial

private abbrev A := MvPolynomial Unit ℚ

private def generator : A := MvPolynomial.X ()

private def tail : Fin 2 → A := Fin.cons 1 (fun _ : Fin 1 => generator + 1)

private def tailSwap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private def swappedTail : Fin 2 → A := Fin.cons (generator + 1) (fun _ : Fin 1 => 1)

private def expectedWord : Fin 3 → A := Fin.cons generator swappedTail

private def movedHeadWord : Fin 3 → A :=
  Fin.cons (generator + 1) (Fin.cons generator (fun _ : Fin 1 => 1))

private def headFixedImage : TensorPower ℚ 3 A :=
  PiTensorProduct.reindex ℚ (fun _ : Fin 3 => A)
    (Equiv.Perm.headFixingHom 2 tailSwap)
    (TensorPower.consEquiv ℚ A 2 (generator ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ tail))

private theorem tail_readout : (fun i : Fin 2 => tail (tailSwap.symm i)) = swappedTail := by
  funext i
  fin_cases i <;> simp [tailSwap, Equiv.swap_apply_def, tail, swappedTail]

private theorem head_fixed_word :
    headFixedImage = PiTensorProduct.tprod ℚ expectedWord := by
  have h := LinearMap.congr_fun
    (TensorPower.permutationRepresentation_headFixing_cons (k := ℚ) (V := A) 2 tailSwap)
    (generator ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ tail)
  simpa only [headFixedImage, expectedWord, symAction, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul, LinearMap.id_apply,
    PiTensorProduct.reindex_tprod, tail_readout, TensorPower.consEquiv_tmul] using h

private def evaluationPoint (i : Fin 3) : ℚ := if i = 1 then 0 else 1

private def slotEval (i : Fin 3) : A →ₗ[ℚ] ℚ :=
  (MvPolynomial.aeval (fun _ : Unit => evaluationPoint i)).toLinearMap

private def readWord : TensorPower ℚ 3 A →ₗ[ℚ] ℚ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin 3) ℚ).compLinearMap slotEval)

private theorem readWord_tprod (a : Fin 3 → A) :
    readWord (PiTensorProduct.tprod ℚ a) = ∏ i : Fin 3, slotEval i (a i) := by
  simp only [readWord, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]

private theorem image_value : readWord headFixedImage = 1 := by
  rw [head_fixed_word, readWord_tprod, Fin.prod_univ_three]
  change slotEval 0 generator * slotEval 1 (generator + 1) * slotEval 2 1 = 1
  norm_num [slotEval, evaluationPoint, generator]

private theorem moved_head_value : readWord (PiTensorProduct.tprod ℚ movedHeadWord) = 0 := by
  rw [readWord_tprod, Fin.prod_univ_three]
  change slotEval 0 (generator + 1) * slotEval 1 generator * slotEval 2 1 = 0
  norm_num [slotEval, evaluationPoint, generator]

example : headFixedImage = PiTensorProduct.tprod ℚ expectedWord := head_fixed_word

example : readWord headFixedImage = 1 := image_value

example : headFixedImage ≠ 0 ∧
    headFixedImage ≠ PiTensorProduct.tprod ℚ movedHeadWord := by
  constructor
  · intro h
    have hz := image_value
    rw [h, map_zero] at hz
    exact zero_ne_one hz
  · intro h
    have hz := congrArg readWord h
    rw [image_value, moved_head_value] at hz
    exact one_ne_zero hz

end MathlibExtTest.HeadFixingReindexPolynomial
