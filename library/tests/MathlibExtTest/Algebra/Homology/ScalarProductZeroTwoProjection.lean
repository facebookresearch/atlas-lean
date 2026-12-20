/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarProductDefectSequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# The integer zero-two scalar-product quotient projection

For the original integer object and scalars zero and two, the native second
cokernel map sends the product projection to the mod-two projection. Its
composition with the actual cokernel descent reads the unit as one. Inserting
the first scalar instead gives zero, so the two projection formulas are
separated by a genuine nonzero quotient value.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.ScalarProductZeroTwoProjection

/-- The original integer module for the zero-two projection calculation. -/
abbrev integerModule : ModuleCat ℤ := ModuleCat.of ℤ ℤ

/-- The actual mod-two target of the native quotient descent. -/
abbrev modTwoModule : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 2)

/-- The first original scalar is zero. -/
abbrev firstScalar : integerModule ⟶ integerModule := (0 : ℤ) • 𝟙 integerModule

/-- The second original scalar is two. -/
abbrev targetScalar : integerModule ⟶ integerModule := (2 : ℤ) • 𝟙 integerModule

/-- The product scalar retains the original ordered zero-two product. -/
abbrev productScalar : integerModule ⟶ integerModule :=
  ((0 : ℤ) * 2) • 𝟙 integerModule

/-- Integer reduction modulo two is the native additive map viewed as integer-linear. -/
def residue : integerModule ⟶ modTwoModule :=
  ModuleCat.ofHom (Int.castRingHom (ZMod 2)).toAddMonoidHom.toIntLinearMap

/-- The residue of the original integer unit is the nonzero mod-two unit. -/
lemma residue_unit : residue.hom (1 : ℤ) = (1 : ZMod 2) := by
  change ((1 : ℤ) : ZMod 2) = 1
  norm_num

/-- The original residue morphism is nonzero. -/
lemma residue_nonzero : residue ≠ 0 := by
  intro h
  have he := congrArg (fun f : integerModule ⟶ modTwoModule => f.hom (1 : ℤ)) h
  rw [residue_unit] at he
  change (1 : ZMod 2) = 0 at he
  exact (by decide : (1 : ZMod 2) ≠ 0) he

/-- Two annihilates the actual mod-two target identity. -/
lemma modTwo_two_identity : (2 : ℤ) • 𝟙 modTwoModule = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  fin_cases x <;> decide

/-- The original second scalar followed by reduction modulo two is zero. -/
lemma targetScalar_residue : targetScalar ≫ residue = 0 := by
  calc
    _ = residue ≫ ((2 : ℤ) • 𝟙 modTwoModule) := by
      simp only [targetScalar, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
        Category.id_comp, Category.comp_id]
    _ = 0 := by rw [modTwo_two_identity, Limits.comp_zero]

/-- The actual second quotient is the unchanged native scalar-product cokernel map. -/
abbrev secondQuotient : cokernel productScalar ⟶ cokernel targetScalar :=
  scalarProductCokernelSecond integerModule 0 2

/-- Native cokernel descent reads the original second-scalar quotient in mod two. -/
def targetReadout : cokernel targetScalar ⟶ modTwoModule :=
  cokernel.desc targetScalar residue targetScalar_residue

/-- The native target quotient projection retains the actual residue morphism. -/
@[reassoc] lemma targetReadout_projection :
    cokernel.π targetScalar ≫ targetReadout = residue :=
  cokernel.π_desc targetScalar residue targetScalar_residue

/-- Direct native map and descent characteristics recover the residue
from the product projection. -/
lemma originalProjection_readout :
    cokernel.π productScalar ≫ secondQuotient ≫ targetReadout = residue := by
  rw [← Category.assoc]
  simp only [secondQuotient, scalarProductCokernelSecond, cokernel.map,
    cokernel.π_desc, Category.id_comp, targetReadout_projection]

/-- The original product projection followed by the actual second quotient is nonzero. -/
lemma originalProjection_nonzero : cokernel.π productScalar ≫ secondQuotient ≠ 0 := by
  intro h
  have hz : residue = 0 := by
    rw [← originalProjection_readout, ← Category.assoc, h, Limits.zero_comp]
  exact residue_nonzero hz

/-- The corrected general projection law gives the actual second-scalar quotient projection. -/
lemma corrected_projection :
    cokernel.π productScalar ≫ secondQuotient = cokernel.π targetScalar :=
  scalarProductCokernelSecond_π integerModule 0 2

/-- Inserting the original first scalar into the target projection gives zero. -/
lemma wrongProjection_zero : firstScalar ≫ cokernel.π targetScalar = 0 := by
  simp only [firstScalar, zero_zsmul, Limits.zero_comp]

/-- The original unit reads as one through the actual native product quotient. -/
lemma originalProjection_unit_readout :
    (cokernel.π productScalar ≫ secondQuotient ≫ targetReadout).hom (1 : ℤ) =
      (1 : ZMod 2) := by
  rw [originalProjection_readout]
  exact residue_unit

/-- The same original unit reads as zero through the erroneous extra-first-scalar formula. -/
lemma wrongProjection_unit_readout :
    (firstScalar ≫ cokernel.π targetScalar ≫ targetReadout).hom (1 : ℤ) = 0 := by
  rw [← Category.assoc, wrongProjection_zero, Limits.zero_comp]
  rfl

/-- The original zero-two data separates the correct and erroneous projection formulas. -/
theorem zero_two_projection_gold :
    cokernel.π productScalar ≫ secondQuotient = cokernel.π targetScalar ∧
      cokernel.π productScalar ≫ secondQuotient ≠ 0 ∧
      (cokernel.π productScalar ≫ secondQuotient ≫ targetReadout).hom (1 : ℤ) = 1 ∧
      (firstScalar ≫ cokernel.π targetScalar ≫ targetReadout).hom (1 : ℤ) = 0 ∧
      cokernel.π productScalar ≫ secondQuotient ≠ firstScalar ≫ cokernel.π targetScalar := by
  refine ⟨corrected_projection, originalProjection_nonzero, originalProjection_unit_readout,
    wrongProjection_unit_readout, ?_⟩
  rw [wrongProjection_zero]
  exact originalProjection_nonzero

end MathlibExtTest.ScalarProductZeroTwoProjection
