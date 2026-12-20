/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarPrimaryPowerRefinement
public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarProjectors
public import MathlibExtTest.Algebra.Homology.MorphismSnakeIntegerTensorLoss
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Nonflat coefficients detect original primary components

The actual four-by-nine torsion row on the mod-thirty-six module is split by
its original coprime scalar data. Tensoring on the right with the public mod-two
coefficient functor preserves that computed split row. Its action on the
nonzero product-torsion unit retains the first projector and kills the second,
although the original second projected class is nonzero. A native tensor
functional proves the tensor unit nonzero, independently of any reflection
or flatness premise; the public integer doubling control remains nonmonic.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open scoped TensorProduct

namespace MathlibExtTest.PrimaryPowerTensorLoss

open MathlibExtTest.MorphismSnakeIntegerTensorLoss

/-- The actual finite integer coefficient module. -/
abbrev modThirtySix : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 36)

/-- The actual original four-by-nine torsion row. -/
abbrev productRow : ShortComplex (ModuleCat ℤ) := scalarProductKernelRow modThirtySix 4 9

/-- Original coprimality earns short exactness of the actual torsion row. -/
lemma productRow_shortExact : productRow.ShortExact :=
  scalarProductKernelRow_shortExact_of_coprime modThirtySix 4 9 (-2) 1 (by norm_num)

/-- The original first endpoint has its actual four-scalar support. -/
lemma firstSupport : (4 : ℤ) • 𝟙 productRow.X₁ = 0 := scalarKernel_annihilator modThirtySix 4

/-- The original third endpoint has its actual nine-scalar support. -/
lemma thirdSupport : (9 : ℤ) • 𝟙 productRow.X₃ = 0 := scalarKernel_annihilator modThirtySix 9

/-- The existing actual first coprime projector on product torsion. -/
def firstProjector : productRow.X₂ ⟶ productRow.X₂ :=
  coprimeScalarFirstProjector productRow productRow_shortExact 4 9 (-2) 1
    firstSupport thirdSupport (by norm_num)

/-- The existing actual third coprime projector on product torsion. -/
def thirdProjector : productRow.X₂ ⟶ productRow.X₂ :=
  coprimeScalarThirdProjector productRow productRow_shortExact 4 9 (-2) 1
    firstSupport thirdSupport (by norm_num)

/-- The actual first projector is the complementary scalar nine. -/
lemma firstProjector_scalar : firstProjector = (9 : ℤ) • 𝟙 productRow.X₂ := by
  simpa only [firstProjector] using
    coprimeScalarFirstProjector_scalar productRow productRow_shortExact 4 9 (-2) 1
      firstSupport thirdSupport (by norm_num)

/-- The actual third projector is the negative Bezout scalar minus eight. -/
lemma thirdProjector_scalar : thirdProjector = (-8 : ℤ) • 𝟙 productRow.X₂ := by
  simpa only [thirdProjector] using
    coprimeScalarThirdProjector_scalar productRow productRow_shortExact 4 9 (-2) 1
      firstSupport thirdSupport (by norm_num)

/-- The original thirty-six endomorphism vanishes on the mod-thirty-six module. -/
lemma thirtySixScalar_zero : (36 : ℤ) • 𝟙 modThirtySix = 0 := by
  apply ModuleCat.hom_ext
  ext x
  change (36 : ℤ) • x = 0
  norm_num [smul_eq_mul]

/-- The original identity lifts to the actual thirty-six torsion kernel. -/
def torsionUnitLift : modThirtySix ⟶ productRow.X₂ :=
  kernel.lift ((36 : ℤ) • 𝟙 modThirtySix) (𝟙 modThirtySix)
    (by rw [thirtySixScalar_zero, CategoryTheory.Limits.comp_zero])

/-- The actual product-torsion unit is the image of the original unit. -/
def torsionUnit : productRow.X₂ := torsionUnitLift.hom (1 : ZMod 36)

/-- The original kernel inclusion reads the actual product-torsion unit as one. -/
lemma torsionUnit_readout :
    (kernel.ι ((36 : ℤ) • 𝟙 modThirtySix)).hom torsionUnit = (1 : ZMod 36) := by
  have H := congrArg (fun f => f.hom (1 : ZMod 36))
    (kernel.lift_ι ((36 : ℤ) • 𝟙 modThirtySix) (𝟙 modThirtySix)
      (by rw [thirtySixScalar_zero, CategoryTheory.Limits.comp_zero]))
  simpa [torsionUnit, torsionUnitLift, ModuleCat.hom_comp] using H

/-- The first original projected torsion class has residue nine. -/
lemma firstProjector_unit_readout :
    (kernel.ι ((36 : ℤ) • 𝟙 modThirtySix)).hom (firstProjector.hom torsionUnit) =
      (9 : ZMod 36) := by
  rw [firstProjector_scalar]
  simp [ModuleCat.hom_zsmul, torsionUnit_readout, smul_eq_mul]

/-- The third original projected torsion class has residue twenty-eight. -/
lemma thirdProjector_unit_readout :
    (kernel.ι ((36 : ℤ) • 𝟙 modThirtySix)).hom (thirdProjector.hom torsionUnit) =
      (28 : ZMod 36) := by
  rw [thirdProjector_scalar]
  norm_num [ModuleCat.hom_zsmul, torsionUnit_readout, smul_eq_mul]

/-- The original third projected torsion class is nonzero. -/
lemma thirdProjector_unit_nonzero : thirdProjector.hom torsionUnit ≠ 0 := by
  intro h
  have H := thirdProjector_unit_readout
  rw [h, map_zero] at H
  norm_num at H

/-- The original mod-thirty-six residue reduces linearly to mod two. -/
def modThirtySixToTwo : ZMod 36 →ₗ[ℤ] ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 36) (ZMod 2)).toAddMonoidHom.toIntLinearMap

/-- Native tensor mapping and multiplication give an actual coefficient detector. -/
def tensorUnitDetector : tensorModTwo.obj productRow.X₂ →ₗ[ℤ] ZMod 2 :=
  ((LinearMap.mul' ℤ (ZMod 2)).comp
    (TensorProduct.map modThirtySixToTwo (LinearMap.id))).comp
      (TensorProduct.map (kernel.ι ((36 : ℤ) • 𝟙 modThirtySix)).hom (LinearMap.id))

/-- The original torsion unit gives an actual pure tensor in the public coefficient object. -/
def primaryTensorUnit : tensorModTwo.obj productRow.X₂ := torsionUnit ⊗ₜ[ℤ] (1 : ZMod 2)

/-- The native coefficient detector reads the actual tensor unit as one. -/
lemma primaryTensorUnit_readout : tensorUnitDetector primaryTensorUnit = (1 : ZMod 2) := by
  simp [tensorUnitDetector, primaryTensorUnit, modThirtySixToTwo, torsionUnit_readout]

/-- The actual tensor unit is nonzero, without a comparison-reflection premise. -/
lemma primaryTensorUnit_nonzero : primaryTensorUnit ≠ 0 := by
  intro h
  have H := primaryTensorUnit_readout
  rw [h, map_zero] at H
  norm_num at H

/-- The public coefficient functor retains the first original primary projection of the unit. -/
lemma tensor_firstProjector_unit :
    (tensorModTwo.map firstProjector).hom primaryTensorUnit = primaryTensorUnit := by
  rw [firstProjector_scalar]
  change ((9 : ℤ) • torsionUnit) ⊗ₜ[ℤ] (1 : ZMod 2) = torsionUnit ⊗ₜ[ℤ] (1 : ZMod 2)
  rw [TensorProduct.smul_tmul]
  norm_num [smul_eq_mul]

/-- The public coefficient functor kills the third original primary projection of the unit. -/
lemma tensor_thirdProjector_unit :
    (tensorModTwo.map thirdProjector).hom primaryTensorUnit = 0 := by
  rw [thirdProjector_scalar]
  change ((-8 : ℤ) • torsionUnit) ⊗ₜ[ℤ] (1 : ZMod 2) = 0
  rw [TensorProduct.smul_tmul]
  norm_num [smul_eq_mul]

/-- The actual split primary torsion row stays short exact under the nonflat coefficient functor. -/
lemma tensor_productRow_shortExact : (productRow.map tensorModTwo).ShortExact :=
  ((scalarProductKernelRow_coprimeSplitting modThirtySix 4 9 (-2) 1
    (by norm_num)).map tensorModTwo).shortExact

/-- Actual primary survival and loss coexist with the genuine integer nonflat control. -/
theorem primary_survival_loss_and_nonflat :
    primaryTensorUnit ≠ 0 ∧ thirdProjector.hom torsionUnit ≠ 0 ∧
      (tensorModTwo.map firstProjector).hom primaryTensorUnit = primaryTensorUnit ∧
      (tensorModTwo.map thirdProjector).hom primaryTensorUnit = 0 ∧
      (productRow.map tensorModTwo).ShortExact ∧
      ¬ Mono (tensorModTwo.map MathlibExtTest.MorphismSnakeIntegerBoundary.integerDouble) :=
  ⟨primaryTensorUnit_nonzero, thirdProjector_unit_nonzero, tensor_firstProjector_unit,
    tensor_thirdProjector_unit, tensor_productRow_shortExact, tensorDouble_not_mono⟩

end MathlibExtTest.PrimaryPowerTensorLoss
