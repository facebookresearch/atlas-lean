/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.ShortComplex.CyclicCompressionZModFourTests
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# The zeroth-derived unit on a torsion cyclic compression

For the forgetful equivalence U from integer modules to abelian groups,
the input in (U.rightDerived 0).obj (ZMod 4) is the original unit applied
to one. The canonical zeroth-derived reader sends it to one and retains
the original multiplication-two and multiplication-three maps.

The unit induces an isomorphism of cyclic compressions. Its quotient
and kernel classes both have nonzero readout two, and the mapped middle
coefficient has readout three. The target short exactness is transported
through this unit comparison from the original compressed sequence.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open MathlibExtTest.CyclicCompressionFunctor

namespace MathlibExtTest.CyclicCompressionRightDerivedZero

local instance : U.Additive := inferInstance
local instance : PreservesFiniteLimits U := by
  have : U.IsRightAdjoint := U.asEquivalence.symm.toAdjunction.isRightAdjoint
  infer_instance
local instance : PreservesFiniteColimits U := by
  have : U.IsLeftAdjoint := U.asEquivalence.toAdjunction.isLeftAdjoint
  infer_instance

abbrev R0 := U.rightDerived 0
local instance : R0.Additive := Functor.additive_of_iso U.rightDerivedZeroIsoSelf.symm
def reader : R0.obj M ⟶ U.obj M := U.rightDerivedZeroIsoSelf.hom.app M
def unitOne : R0.obj M := U.toRightDerivedZero.app M (1 : ZMod 4)

/-- The input is the original degree-zero unit value, before its reader. -/
theorem reader_unitOne : reader unitOne = (1 : ZMod 4) := by
  let one : U.obj M := (1 : ZMod 4)
  have h : U.toRightDerivedZero.app M ≫ reader = 𝟙 (U.obj M) :=
    U.rightDerivedZeroIsoSelf_inv_hom_id_app M
  exact Eq.trans
    (AddCommGrpCat.comp_apply (U.toRightDerivedZero.app M) reader one).symm
    (Eq.trans (congrArg (fun f : U.obj M ⟶ U.obj M => f one) h)
      (AddCommGrpCat.id_apply (U.obj M) one))

/-- The canonical reader retains every original endomorphism of ZMod 4. -/
theorem reader_map (f : M ⟶ M) (x : R0.obj M) :
    reader (R0.map f x) = f (reader x) := by
  have h := congrArg (fun g : R0.obj M ⟶ U.obj M => g x)
    (U.rightDerivedZeroIsoSelf.hom.naturality f)
  change reader (R0.map f x) = f (reader x) at h
  exact h

abbrev T0 := CyclicCompression.compressed (R0.map two) (R0.map two) (R0.map two)
  (by rw [← R0.map_comp, two_sq, R0.map_zero])
  (by rw [← R0.map_comp, two_sq, R0.map_zero])
  (by rw [← R0.map_comp, two_sq, R0.map_zero])

def quotientClass : T0.X₁ := cokernel.π (R0.map two) unitOne
theorem quotientClass_read : reader (T0.f quotientClass) = (2 : ZMod 4) := by
  have h := congrArg (fun f : R0.obj M ⟶ R0.obj M => f unitOne)
    (CyclicCompression.π_comp_f (R0.map two) (R0.map two) (R0.map two)
      (by rw [← R0.map_comp, two_sq, R0.map_zero])
      (by rw [← R0.map_comp, two_sq, R0.map_zero])
      (by rw [← R0.map_comp, two_sq, R0.map_zero]))
  change T0.f quotientClass = R0.map two unitOne at h
  have ht : (two (reader unitOne) : ZMod 4) = (2 : ZMod 4) :=
    Eq.trans (congrArg (fun x : ZMod 4 => two x) reader_unitOne)
      (Eq.trans (two_apply 1) (mul_one (2 : ZMod 4)))
  exact Eq.trans (congrArg (fun x : R0.obj M => reader x) h)
    (Eq.trans (reader_map two unitOne) ht)

theorem quotientClass_ne_zero : quotientClass ≠ 0 := by
  intro h
  have e := quotientClass_read
  rw [h, map_zero, map_zero] at e
  exact (by decide : (0 : ZMod 4) ≠ 2) e

def kernelClass : T0.X₃ := T0.g unitOne
theorem kernelClass_read :
    reader (kernel.ι (R0.map two) kernelClass) = (2 : ZMod 4) := by
  have h := congrArg (fun f : R0.obj M ⟶ R0.obj M => f unitOne)
    (CyclicCompression.g_comp_ι (R0.map two) (R0.map two) (R0.map two)
      (by rw [← R0.map_comp, two_sq, R0.map_zero])
      (by rw [← R0.map_comp, two_sq, R0.map_zero])
      (by rw [← R0.map_comp, two_sq, R0.map_zero]))
  change kernel.ι (R0.map two) kernelClass = R0.map two unitOne at h
  have ht : (two (reader unitOne) : ZMod 4) = (2 : ZMod 4) :=
    Eq.trans (congrArg (fun x : ZMod 4 => two x) reader_unitOne)
      (Eq.trans (two_apply 1) (mul_one (2 : ZMod 4)))
  exact Eq.trans (congrArg (fun x : R0.obj M => reader x) h)
    (Eq.trans (reader_map two unitOne) ht)

theorem kernelClass_ne_zero : kernelClass ≠ 0 := by
  intro h
  have e := kernelClass_read
  rw [h, map_zero, map_zero] at e
  exact (by decide : (0 : ZMod 4) ≠ 2) e

/-- The three original naturality squares give the cyclic unit comparison. -/
def unitMap : T ⟶ T0 :=
  CyclicCompression.map (U.map two) (U.map two) (U.map two)
    (by rw [← U.map_comp, two_sq, U.map_zero])
    (by rw [← U.map_comp, two_sq, U.map_zero])
    (by rw [← U.map_comp, two_sq, U.map_zero])
    (R0.map two) (R0.map two) (R0.map two)
    (by rw [← R0.map_comp, two_sq, R0.map_zero])
    (by rw [← R0.map_comp, two_sq, R0.map_zero])
    (by rw [← R0.map_comp, two_sq, R0.map_zero])
    (U.toRightDerivedZero.app M) (U.toRightDerivedZero.app M)
    (U.toRightDerivedZero.naturality two)
    (U.toRightDerivedZero.naturality two)
    (U.toRightDerivedZero.naturality two)

/-- The cyclic unit map sends the previous quotient class to the
quotient of the original degree-zero unit value. -/
theorem unitMap_targetClass : unitMap.τ₁ targetClass = quotientClass := by
  have hp := congrArg (fun f : U.obj M ⟶ T.X₁ => f (1 : ZMod 4))
    (CyclicCompression.mapFunctorIso_π U two two two two_sq two_sq two_sq)
  change targetClass = cokernel.π (U.map two) (1 : ZMod 4) at hp
  have h := congrArg (fun f : U.obj M ⟶ T0.X₁ => f (1 : ZMod 4))
    (CyclicCompression.π_comp_map_τ₁ (U.map two) (U.map two) (U.map two)
      (by rw [← U.map_comp, two_sq, U.map_zero])
      (by rw [← U.map_comp, two_sq, U.map_zero])
      (by rw [← U.map_comp, two_sq, U.map_zero])
      (R0.map two) (R0.map two) (R0.map two)
      (by rw [← R0.map_comp, two_sq, R0.map_zero])
      (by rw [← R0.map_comp, two_sq, R0.map_zero])
      (by rw [← R0.map_comp, two_sq, R0.map_zero])
      (U.toRightDerivedZero.app M) (U.toRightDerivedZero.app M)
      (U.toRightDerivedZero.naturality two)
      (U.toRightDerivedZero.naturality two)
      (U.toRightDerivedZero.naturality two))
  change unitMap.τ₁ (cokernel.π (U.map two) (1 : ZMod 4)) = quotientClass at h
  exact Eq.trans (congrArg (fun y : T.X₁ => unitMap.τ₁ y) hp) h

theorem unitMap_isIso : IsIso unitMap := by
  have hs : U.map two ≫ U.toRightDerivedZero.app M =
      U.toRightDerivedZero.app M ≫ R0.map two :=
    U.toRightDerivedZero.naturality two
  have : IsIso unitMap.τ₁ := by
    change IsIso (cokernel.map (U.map two) (R0.map two)
      (U.toRightDerivedZero.app M) (U.toRightDerivedZero.app M) hs)
    infer_instance
  have : IsIso unitMap.τ₂ := by
    change IsIso (U.toRightDerivedZero.app M)
    infer_instance
  have : IsIso unitMap.τ₃ := by
    change IsIso (kernel.map (U.map two) (R0.map two)
      (U.toRightDerivedZero.app M) (U.toRightDerivedZero.app M) hs)
    infer_instance
  exact ShortComplex.isIso_of_isIso unitMap

theorem target_shortExact : T0.ShortExact := by
  have : IsIso unitMap := unitMap_isIso
  exact ShortComplex.shortExact_of_iso (asIso unitMap)
    (CyclicCompression.shortExact_mapped U two two two two_sq two_sq two_sq
      two_exact two_exact two_exact)

theorem coefficient_three_read :
    reader (R0.map three unitOne) = (3 : ZMod 4) := by
  have ht : (three (reader unitOne) : ZMod 4) = (3 : ZMod 4) :=
    Eq.trans (congrArg (fun x : ZMod 4 => three x) reader_unitOne)
      (Eq.trans (three_apply 1) (mul_one (3 : ZMod 4)))
  exact Eq.trans (reader_map three unitOne) ht

theorem coefficient_three_not_unit : R0.map three unitOne ≠ unitOne := by
  intro h
  have e := congrArg reader h
  rw [coefficient_three_read, reader_unitOne] at e
  exact (by decide : (3 : ZMod 4) ≠ 1) e

end MathlibExtTest.CyclicCompressionRightDerivedZero
