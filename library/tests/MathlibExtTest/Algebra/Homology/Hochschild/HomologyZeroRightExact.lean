/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Algebra.Homology.Hochschild.HomologyZeroMaps
import MathlibExt.Algebra.Module.CommutingOpposite
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Data.ZMod.Basic

/-!
# The Hochschild class map for reduction modulo six

The exact sequence of integral coefficient modules given by multiplication by six and
reduction modulo six stays right exact under degree-zero Hochschild homology of ℤ. The
reduction sends the native class of one to a nonzero class and kills the native class of six.
-/

noncomputable section

open ModuleCat.Algebra.Hochschild

namespace MathlibExtTest.Hochschild.HomologyZeroRightExact

local instance intScalarsComm (M : Type) [AddCommGroup M] : SMulCommClass ℤ ℤ M where
  smul_comm a b m := by rw [← mul_smul, ← mul_smul, mul_comm a b]

local instance oppositeIntAction (M : Type) [AddCommGroup M] : Module ℤᵐᵒᵖ M :=
  Module.oppositeOfCommutingAction ℤ M

local instance oppositeIntComm (M : Type) [AddCommGroup M] : SMulCommClass ℤ ℤᵐᵒᵖ M :=
  Module.oppositeOfCommutingAction_smulComm ℤ M

local instance oppositeIntTower (M : Type) [AddCommGroup M] : IsScalarTower ℤ ℤᵐᵒᵖ M where
  smul_assoc r a m := by
    change (r * MulOpposite.unop a) • m = r • (MulOpposite.unop a • m)
    exact mul_smul _ _ _

private def mulSix : ℤ →ₗ[ℤ] ℤ := LinearMap.toSpanSingleton ℤ ℤ (6 : ℤ)

private def reduce : ℤ →ₗ[ℤ] ZMod 6 := LinearMap.toSpanSingleton ℤ (ZMod 6) (1 : ZMod 6)

private theorem mulSix_apply (x : ℤ) : mulSix x = 6 * x := by
  change x • (6 : ℤ) = 6 * x
  rw [zsmul_eq_mul, mul_comm]
  exact congrArg (fun z : ℤ => (6 : ℤ) * z) (@Int.cast_id x)

private theorem reduce_apply (x : ℤ) : reduce x = (x : ZMod 6) := by
  change x • (1 : ZMod 6) = (x : ZMod 6)
  rw [zsmul_eq_mul, mul_one]

private theorem exactCoefficients : Function.Exact mulSix reduce := by
  intro x
  rw [reduce_apply]
  have hx : (x : ZMod 6) = 0 ↔ (6 : ℤ) ∣ x := ZMod.intCast_zmod_eq_zero_iff_dvd x 6
  rw [hx]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, (mulSix_apply z).trans hz.symm⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, hz.symm.trans (mulSix_apply z)⟩

private theorem reduce_surjective : Function.Surjective reduce := by
  have h : Function.Surjective (fun x : ℤ => (x : ZMod 6)) := ZMod.intCast_surjective
  intro y
  obtain ⟨x, hx⟩ := h y
  exact ⟨x, (reduce_apply x).trans hx⟩

private theorem mapRight {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (f : M →ₗ[ℤ] N) (a : ℤ) (m : M) :
    f (MulOpposite.op a • m) = MulOpposite.op a • f m := f.map_smul a m

private theorem intId_apply (a : ℤ) : (NonUnitalAlgHom.id ℤ ℤ) a = a := rfl

private theorem mapLeftAtId {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (f : M →ₗ[ℤ] N) (a : ℤ) (m : M) :
    f (a • m) = (NonUnitalAlgHom.id ℤ ℤ) a • f m := by
  rw [intId_apply]
  exact f.map_smul a m

private theorem mapRightAtId {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (f : M →ₗ[ℤ] N) (a : ℤ) (m : M) :
    f (MulOpposite.op a • m) = MulOpposite.op ((NonUnitalAlgHom.id ℤ ℤ) a) • f m := by
  rw [intId_apply]
  exact mapRight f a m

private def mulSixH0 : (homology ℤ ℤ ℤ 0).carrier →ₗ[ℤ] (homology ℤ ℤ ℤ 0).carrier :=
  rawHomologyLinearMap (NonUnitalAlgHom.id ℤ ℤ) mulSix (mapLeftAtId mulSix) (mapRightAtId mulSix) 0

private def reduceH0 : (homology ℤ ℤ ℤ 0).carrier →ₗ[ℤ] (homology ℤ ℤ (ZMod 6) 0).carrier :=
  rawHomologyLinearMap (NonUnitalAlgHom.id ℤ ℤ) reduce (mapLeftAtId reduce) (mapRightAtId reduce) 0

private theorem reduceH0_class (x : ℤ) :
    reduceH0 (zeroClassMap ℤ ℤ ℤ x) = zeroClassMap ℤ ℤ (ZMod 6) (x : ZMod 6) := by
  have h : reduceH0 (zeroClassMap ℤ ℤ ℤ x) = zeroClassMap ℤ ℤ (ZMod 6) (reduce x) :=
    homologyZeroMap_zeroClassMap (NonUnitalAlgHom.id ℤ ℤ) reduce
      (mapLeftAtId reduce) (mapRightAtId reduce) x
  exact h.trans (congrArg (zeroClassMap ℤ ℤ (ZMod 6)) (reduce_apply x))

example : Function.Exact mulSixH0 reduceH0 :=
  homologyZeroMap_exact mulSix reduce mulSix.map_smul (mapRight mulSix)
    reduce.map_smul (mapRight reduce) exactCoefficients reduce_surjective

example : Function.Surjective reduceH0 :=
  homologyZeroMap_surjective (NonUnitalAlgHom.id ℤ ℤ) reduce (mapLeftAtId reduce)
    (mapRightAtId reduce) reduce_surjective

example : reduceH0 (zeroClassMap ℤ ℤ ℤ 1) = zeroClassMap ℤ ℤ (ZMod 6) 1 := by
  have hOne : ((1 : ℤ) : ZMod 6) = (1 : ZMod 6) := Int.cast_one
  exact (reduceH0_class 1).trans (congrArg (zeroClassMap ℤ ℤ (ZMod 6)) hOne)

example : zeroClassMap ℤ ℤ (ZMod 6) 1 ≠ 0 := by
  intro hz
  have h := congrArg (homologyZeroSymmetricEquiv ℤ ℤ (ZMod 6) (by intros; rfl)) hz
  rw [homologyZeroSymmetricEquiv_zeroClassMap, map_zero] at h
  exact (by decide : (1 : ZMod 6) ≠ 0) h

example : ¬ Function.Injective reduceH0 := by
  intro h
  have hz : reduceH0 (zeroClassMap ℤ ℤ ℤ 6) = 0 := by
    have h6 : ((6 : ℤ) : ZMod 6) = 0 := by decide
    exact (reduceH0_class 6).trans
      ((congrArg (zeroClassMap ℤ ℤ (ZMod 6)) h6).trans (map_zero _))
  have hk : zeroClassMap ℤ ℤ ℤ 6 = 0 := h (hz.trans (reduceH0.map_zero.symm))
  have h6 := congrArg (homologyZeroSymmetricEquiv ℤ ℤ ℤ (by intros; rfl)) hk
  rw [homologyZeroSymmetricEquiv_zeroClassMap, map_zero] at h6
  exact (by decide : (6 : ℤ) ≠ 0) h6

end MathlibExtTest.Hochschild.HomologyZeroRightExact
