/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientComplex
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.Notation
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Abel
meta import Mathlib.Tactic.FinCases

/-!
# Two nonzero terms in the adjoint coefficient differential

For the integer matrix units x = E01 and y = E10, the coefficient is x itself, with the
native adjoint action. On (x ∧ y) ⊗ x, the bracket and action terms have distinct tensor
coordinates and each contributes minus one to the chosen detector. The constructed full
differential has detector value minus two, so omitting either term changes the actual map.
-/

noncomputable section

open ChevalleyEilenberg
open scoped TensorProduct
attribute [local instance] LieRing.ofAssociativeRing

namespace CoefficientDecompositionTests

private abbrev A := Matrix (Fin 2) (Fin 2) ℤ
private def x : A := Matrix.single 0 1 1
private def y : A := Matrix.single 1 0 1
private def h : A := Matrix.single 0 0 1 - Matrix.single 1 1 1
private def pair : Fin 2 → A := ![x, y]
private def word : ⋀[ℤ]^2 A := exteriorPower.ιMulti ℤ 2 pair

private lemma commutator : ⁅x, y⁆ = h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [LieRing.of_associative_ring_bracket, Matrix.mul_apply,
      Fin.sum_univ_two, x, y, h, Matrix.single]

private lemma reverse_commutator : ⁅y, x⁆ = -h := by
  rw [← lie_skew y x, commutator]

private def coordinate : A →ₗ[ℤ] ℤ where
  toFun a := a 0 0 + a 0 1
  map_add' a b := by
    change (a 0 0 + b 0 0) + (a 0 1 + b 0 1) =
      (a 0 0 + a 0 1) + (b 0 0 + b 0 1)
    abel
  map_smul' r a := by
    change r * a 0 0 + r * a 0 1 = r * (a 0 0 + a 0 1)
    exact (mul_add r (a 0 0) (a 0 1)).symm

private def detector : (⋀[ℤ]^1 A) ⊗[ℤ] A →ₗ[ℤ] ℤ :=
  (LinearMap.mul' ℤ ℤ).comp
    (TensorProduct.map (coordinate.comp (exteriorPower.oneEquiv ℤ A).toLinearMap) coordinate)

private lemma detector_tmul (a : ⋀[ℤ]^1 A) (m : A) :
    detector (a ⊗ₜ[ℤ] m) = coordinate (exteriorPower.oneEquiv ℤ A a) * coordinate m := by
  change (LinearMap.mul' ℤ ℤ)
    (TensorProduct.map (coordinate.comp (exteriorPower.oneEquiv ℤ A).toLinearMap)
      coordinate (a ⊗ₜ[ℤ] m)) = _
  rw [TensorProduct.map_tmul, LinearMap.mul'_apply]
  rfl

private lemma bracket_value :
    detector ((differential ℤ A 1).rTensor A (word ⊗ₜ[ℤ] x)) = -1 := by
  rw [LinearMap.rTensor_tmul, detector_tmul, word, differential_apply_ιMulti]
  have hi : Finset.Ici (0 : Fin 1) = {0} := by decide
  change coordinate (exteriorPower.oneEquiv ℤ A
    (∑ i : Fin 1, ∑ j ∈ Finset.Ici i, (-1 : ℤ) ^ (i.val + j.val + 1) •
      exteriorPower.ιMulti ℤ 1
        (Matrix.vecCons ⁅pair i.castSucc, pair j.succ⁆
          (j.removeNth (i.castSucc.removeNth pair))))) * coordinate x = -1
  rw [Fin.sum_univ_one, hi, Finset.sum_singleton, map_smul,
    exteriorPower.oneEquiv_ιMulti]
  change coordinate ((-1 : ℤ) • ⁅x, y⁆) * coordinate x = -1
  rw [commutator, map_smul]
  norm_num [coordinate, x, h, Matrix.single]

private lemma action_value :
    detector (coefficientActionBoundary ℤ A A 1 (word ⊗ₜ[ℤ] x)) = -1 := by
  rw [word, coefficientActionBoundary_apply_ιMulti_tmul]
  rw [map_sum]
  change (∑ i : Fin 2, detector ((-1 : ℤ) ^ (i.val + 1) •
    (exteriorPower.ιMulti ℤ 1 (pair ∘ i.succAbove) ⊗ₜ[ℤ] ⁅pair i, x⁆))) = -1
  rw [Fin.sum_univ_two]
  simp only [map_smul, detector_tmul, exteriorPower.oneEquiv_ιMulti]
  norm_num [pair, coordinate, x, y, h, Matrix.single,
    LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two]

private lemma total_value : detector (coefficientDifferential ℤ A A 1 (word ⊗ₜ[ℤ] x)) = -2 := by
  rw [coefficientDifferential_eq_bracket_add_action, LinearMap.add_apply,
    map_add, bracket_value, action_value]
  norm_num

example : detector ((differential ℤ A 1).rTensor A (word ⊗ₜ[ℤ] x)) = -1 := bracket_value
example : detector (coefficientActionBoundary ℤ A A 1 (word ⊗ₜ[ℤ] x)) = -1 := action_value
example : detector (coefficientDifferential ℤ A A 1 (word ⊗ₜ[ℤ] x)) = -2 := total_value

example : coefficientDifferential ℤ A A 1 (word ⊗ₜ[ℤ] x) ≠
    coefficientActionBoundary ℤ A A 1 (word ⊗ₜ[ℤ] x) := by
  intro he
  have hd := congrArg detector he
  rw [total_value, action_value] at hd
  norm_num at hd

end CoefficientDecompositionTests
