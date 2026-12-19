/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.IntegerPowerQuotient
public import MathlibExtTest.Algebra.Homology.SequentialRoosPowerTwoTests
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.Tactic.NormNum

/-!
# Actual nonflat scalar extension does not transport the Snake row exactness

The original integral row Z --2→ Z → ZMod2 is short exact. Native scalar
extension by the NONFLAT integral coefficient ZMod2 is right exact, but its
image of the original first monomorphism kills the nonzero tagged tensor
1⊗1. The native tensor right-unit reader proves nonzeroness. This is an
actual finite-limit preservation failure, not an assumed obstruction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings

namespace MathlibExtTest.SequentialSnakeNonflatTensor

local notation "H" => MathlibExtTest.SequentialRoosPowerTwo.TensorCoefficients.H
local notation "f" => MathlibExtTest.SequentialRoosPowerTwo.TensorCoefficients.scalarRingHom
local notation "Z" => CategoryTheory.ShortComplex.IntegerQuotient.Z
local notation "M" => (ModuleCat.restrictScalars f).obj (ModuleCat.of (ZMod 2) (ZMod 2))

/-- This is the native tagged tensor in the ACTUAL scalar-extended original module. -/
def unit : H.obj Z := (1 : ZMod 2) ⊗ₜ[ℤ,f] (1 : ℤ)

/-- The native right-unit tensor reader retains the original nonzero coefficient class. -/
theorem unit_reader : (TensorProduct.rid ℤ M) unit = (1 : ZMod 2) := by
  change (TensorProduct.rid ℤ M) ((1 : M) ⊗ₜ[ℤ] (1 : ℤ)) = (1 : M)
  rw [TensorProduct.rid_tmul, one_smul]

/-- The input tensor is genuinely nonzero before taking any kernel or cokernel. -/
theorem unit_nonzero : unit ≠ 0 := by
  intro h
  have hr := congrArg (TensorProduct.rid ℤ M) h
  rw [unit_reader, map_zero] at hr
  norm_num at hr

/-- The ORIGINAL integer multiplication by two becomes a map killing the actual tensor unit. -/
theorem scalar_two_kills_unit :
    (H.map (CategoryTheory.ShortComplex.IntegerQuotient.scalar 2)).hom unit = 0 := by
  change (ModuleCat.extendScalars f).map
    (CategoryTheory.ShortComplex.IntegerQuotient.scalar 2)
    ((1 : ZMod 2) ⊗ₜ[ℤ,f] (1 : ℤ)) = 0
  rw [ModuleCat.ExtendScalars.map_tmul, CategoryTheory.ShortComplex.IntegerQuotient.scalar_apply]
  change (1 : M) ⊗ₜ[ℤ] ((2 : ℤ) • (1 : ℤ)) = 0
  have hc : ((2 : ℤ) • (1 : M)) ⊗ₜ[ℤ] (1 : ℤ) =
      (1 : M) ⊗ₜ[ℤ] ((2 : ℤ) • (1 : ℤ)) :=
    TensorProduct.CompatibleSMul.smul_tmul _ _ _
  have hm : (2 : ℤ) • (1 : M) = 0 := by
    change f (2 : ℤ) * (1 : ZMod 2) = 0
    norm_num [MathlibExtTest.SequentialRoosPowerTwo.TensorCoefficients.scalarRingHom]
  rw [← hc, hm, TensorProduct.zero_tmul]

/-- Native scalar extension fails monicity on the ACTUAL original first map. -/
theorem scalar_two_not_mono :
    ¬ Mono (H.map (CategoryTheory.ShortComplex.IntegerQuotient.scalar 2)) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective _).mp h
  have hz : (H.map (CategoryTheory.ShortComplex.IntegerQuotient.scalar 2)).hom unit =
      (H.map (CategoryTheory.ShortComplex.IntegerQuotient.scalar 2)).hom 0 := by
    rw [scalar_two_kills_unit, map_zero]
  exact unit_nonzero (hi hz)

/-- The original positive-modulus scalar is mono before applying the nonflat functor. -/
theorem original_scalar_two_mono :
    Mono (CategoryTheory.ShortComplex.IntegerQuotient.scalar 2) :=
  (CategoryTheory.ShortComplex.IntegerQuotient.row_shortExact 2 (by decide)).mono_f

/-- The same NATIVE scalar-extension functor is right exact. -/
theorem scalar_extension_rightExact : PreservesFiniteColimits H := by
  letI : PreservesColimits H :=
    (ModuleCat.extendRestrictScalarsAdj f).leftAdjoint_preservesColimits
  infer_instance

/-- Finite left-exactness cannot be assumed for this actual nonflat coefficient functor. -/
theorem scalar_extension_not_preservesFiniteLimits : ¬ PreservesFiniteLimits H := by
  intro h
  letI := h
  letI : H.PreservesMonomorphisms :=
    CategoryTheory.preservesMonomorphisms_of_preservesLimitsOfShape H
  letI : Mono (CategoryTheory.ShortComplex.IntegerQuotient.scalar 2) := original_scalar_two_mono
  apply scalar_two_not_mono
  infer_instance

/-- The coefficient object itself is the previously earned NONFLAT integral module. -/
theorem coefficient_not_flat : ¬ Module.Flat ℤ (ZMod 2) :=
  MathlibExtTest.SequentialRoosPowerTwo.first_module_not_flat

end MathlibExtTest.SequentialSnakeNonflatTensor
