/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/GroupTheory/CoprodI.lean` (Mathlib): the free-group and free-product factorization,
the conversion to integer powers, and the cardinality bound for the cyclic factors.
Copyright (c) 2021 David Wärn. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: David Wärn, Joachim Breitner
-/

module

public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.CoprodI
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A free subgroup of rank two in `SL(2, ℤ)`

The upper and lower shears with off-diagonal coefficient `2` freely generate a subgroup.
We apply the free-product ping-pong lemma to the action on integer column vectors. The two
sets distinguish which coordinate has larger absolute value. Every nonzero power of one
shear sends the other set into its own.

## References

* Clara Löh, *Geometric Group Theory*, lecture notes (July 29, 2022), Example 3.4.1.
  <https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf>
-/

open scoped MatrixGroups Pointwise

namespace MathlibExt.GroupTheory.SL2ZFreeSubgroup

open Matrix.SpecialLinearGroup

/-- The upper shear `[[1, 2], [0, 1]]` and lower shear `[[1, 0], [2, 1]]`, in that order. -/
@[expose] public def generators : Fin 2 → SL(2, ℤ) :=
  ![transvection (show (0 : Fin 2) ≠ 1 by decide) 2,
    transvection (show (1 : Fin 2) ≠ 0 by decide) 2]

/-- The free group homomorphism sending the two free generators to the two integral shears. -/
@[expose] public def shearMap : FreeGroup (Fin 2) →* SL(2, ℤ) := FreeGroup.lift generators

@[simp] public theorem shearMap_of (i : Fin 2) : shearMap (FreeGroup.of i) = generators i :=
  FreeGroup.lift_apply_of

/-- The transvection with coefficient `2 * n`, as a homomorphism in the integer `n`. -/
private def transvectionHom {i j : Fin 2} (hij : i ≠ j) : Multiplicative ℤ →* SL(2, ℤ) where
  toFun n := transvection hij (2 * n.toAdd)
  map_one' := by
    change transvection hij (2 * 0 : ℤ) = 1
    rw [mul_zero, transvection_coeff_zero]
  map_mul' a b := by
    change transvection hij (2 * (a.toAdd + b.toAdd)) =
      transvection hij (2 * a.toAdd) * transvection hij (2 * b.toAdd)
    rw [mul_add, transvection_add]

private theorem transvection_zpow_two {i j : Fin 2} (hij : i ≠ j) (n : ℤ) :
    (transvection hij (2 : ℤ)) ^ n = transvection hij (2 * n) := by
  calc
    (transvection hij (2 : ℤ)) ^ n =
        (transvectionHom hij (Multiplicative.ofAdd (1 : ℤ))) ^ n := by
      change (transvection hij (2 : ℤ)) ^ n = (transvection hij (2 * 1 : ℤ)) ^ n
      rw [mul_one]
    _ = transvectionHom hij ((Multiplicative.ofAdd (1 : ℤ)) ^ n) :=
      (map_zpow (transvectionHom hij) (Multiplicative.ofAdd (1 : ℤ)) n).symm
    _ = transvection hij (2 * n) := by
      change transvection hij (2 * (n • (1 : ℤ))) = _
      simp

private theorem upper_smul (a : ℤ) (v : Fin 2 → ℤ) :
    (transvection (show (0 : Fin 2) ≠ 1 by decide) a) • v = ![v 0 + a * v 1, v 1] := by
  ext i
  fin_cases i <;>
    simp [Matrix.SpecialLinearGroup.smul_def, transvection_coe, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.one_apply, Matrix.single_apply]

private theorem lower_smul (a : ℤ) (v : Fin 2 → ℤ) :
    (transvection (show (1 : Fin 2) ≠ 0 by decide) a) • v = ![v 0, v 1 + a * v 0] := by
  ext i
  fin_cases i <;>
    simp [Matrix.SpecialLinearGroup.smul_def, transvection_coe, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.one_apply, Matrix.single_apply, add_comm]

private theorem abs_lt_abs_add_two_mul {n x y : ℤ} (hn : n ≠ 0) (h : |x| < |y|) :
    |y| < |x + 2 * n * y| := by
  have hn' : 1 ≤ |n| := by
    have := abs_pos.mpr hn
    omega
  have hmul := mul_le_mul_of_nonneg_right hn' (abs_nonneg y)
  have htriangle := abs_add_le (x + 2 * n * y) (-x)
  rw [show x + 2 * n * y + -x = 2 * n * y by ring, abs_neg, abs_mul, abs_mul] at htriangle
  norm_num at htriangle
  linarith

/-- The first set has a larger first coordinate in absolute value; the second reverses this. -/
private def cones : Fin 2 → Set (Fin 2 → ℤ) :=
  ![{v | |v 1| < |v 0|}, {v | |v 0| < |v 1|}]

/-- The homomorphism on each of the two infinite cyclic summands. -/
private def summand (i : Fin 2) : FreeGroup Unit →* SL(2, ℤ) :=
  FreeGroup.lift fun _ => generators i

private theorem coprod_injective : Function.Injective (Monoid.CoprodI.lift summand) := by
  apply Monoid.CoprodI.lift_injective_of_ping_pong summand _ cones
  · intro i
    fin_cases i
    · exact ⟨![1, 0], by norm_num [cones]⟩
    · exact ⟨![0, 1], by norm_num [cones]⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro v hv hw
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change |v 1| < |v 0| at hv
      change |v 0| < |v 1| at hw
      exact lt_asymm hv hw
    · change |v 0| < |v 1| at hv
      change |v 1| < |v 0| at hw
      exact lt_asymm hv hw
    · exact (hij rfl).elim
  · intro i j hij
    refine FreeGroup.freeGroupUnitEquivInt.forall_congr_left.mpr ?_
    intro n h
    have hn : n ≠ 0 := by
      rintro rfl
      apply h
      simp [FreeGroup.freeGroupUnitEquivInt]
    change summand i (FreeGroup.of () ^ n) • cones j ⊆ cones i
    simp only [map_zpow, summand, FreeGroup.lift_apply_of]
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.mp hw
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change |v 0| < |v 1| at hv
      change ((transvection (show (0 : Fin 2) ≠ 1 by decide) (2 : ℤ)) ^ n) • v ∈ cones 0
      rw [transvection_zpow_two, upper_smul]
      exact abs_lt_abs_add_two_mul hn hv
    · change |v 1| < |v 0| at hv
      change ((transvection (show (1 : Fin 2) ≠ 0 by decide) (2 : ℤ)) ^ n) • v ∈ cones 1
      rw [transvection_zpow_two, lower_smul]
      exact abs_lt_abs_add_two_mul hn hv
    · exact (hij rfl).elim
  · exact Or.inr ⟨(0 : Fin 2), by
      rw [FreeGroup.freeGroupUnitEquivInt.cardinal_eq, Cardinal.mk_denumerable]
      exact Cardinal.natCast_le_aleph0⟩

/-- The two integral shears satisfy no nontrivial free group relation. -/
public theorem shearMap_injective : Function.Injective shearMap := by
  have h : shearMap = (Monoid.CoprodI.lift summand).comp
      (@freeGroupEquivCoprodI (Fin 2)).toMonoidHom := by
    ext i
    simp [summand]
  rw [h, MonoidHom.coe_comp]
  exact coprod_injective.comp freeGroupEquivCoprodI.injective

/-- The subgroup generated by the two integral shears, presented as the range of `shearMap`. -/
@[expose] public def shearSubgroup : Subgroup SL(2, ℤ) := shearMap.range

/-- The range of the free group map is exactly the subgroup generated by the two given matrices. -/
public theorem shearSubgroup_eq_closure : shearSubgroup = Subgroup.closure (Set.range generators) :=
  FreeGroup.range_lift_eq_closure

/-- The subgroup of `SL(2, ℤ)` generated by the two shears is free on two generators. -/
public noncomputable def freeGroupEquivShearSubgroup : FreeGroup (Fin 2) ≃* shearSubgroup :=
  MonoidHom.ofInjective shearMap_injective

/-- **A free subgroup of rank two in `SL(2, ℤ)`.** The matrices `[[1, 2], [0, 1]]` and
`[[1, 0], [2, 1]]` freely generate a free subgroup of rank two in `SL(2, ℤ)`: they are the two
elements of a free group basis of the subgroup they generate.

Source: Clara Löh, *Geometric Group Theory*, lecture notes (July 29, 2022), Example 3.4.1. -/
public theorem exists_freeGroupBasis :
    ∃ basis : FreeGroupBasis (Fin 2)
        (Subgroup.closure ({generators 0, generators 1} : Set SL(2, ℤ))),
      (basis 0 : SL(2, ℤ)) = generators 0 ∧ (basis 1 : SL(2, ℤ)) = generators 1 := by
  have hrange : Set.range generators = ({generators 0, generators 1} : Set SL(2, ℤ)) := by
    ext g
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h) <;> simp [← h]
    · rintro (h | h) <;> simp [h]
  have hsub : shearSubgroup = Subgroup.closure ({generators 0, generators 1} : Set SL(2, ℤ)) := by
    rw [shearSubgroup_eq_closure, hrange]
  let e : FreeGroup (Fin 2) ≃*
      Subgroup.closure ({generators 0, generators 1} : Set SL(2, ℤ)) :=
    freeGroupEquivShearSubgroup.trans (MulEquiv.subgroupCongr hsub)
  have he : ∀ i, ((e (FreeGroup.of i) : _) : SL(2, ℤ)) = generators i := by
    intro i
    change ((MonoidHom.ofInjective shearMap_injective (FreeGroup.of i) : shearSubgroup) :
      SL(2, ℤ)) = generators i
    rw [MonoidHom.ofInjective_apply, shearMap_of]
  exact ⟨FreeGroupBasis.ofRepr e.symm, he 0, he 1⟩

end MathlibExt.GroupTheory.SL2ZFreeSubgroup
