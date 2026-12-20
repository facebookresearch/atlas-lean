/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarProductLayers
public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarProjectors
public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarCoefficientTransport
public import MathlibExtTest.Algebra.Homology.MorphismSnakeIntegerTensorLoss
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Nonzero complementary coprime projectors in the native mod-six product kernel

The native kernel of multiplication by six on ZMod6 has an original lifted
unit. The computed coprime-support projectors for two and three read that unit
as three and four; the second value retains the negative Bezout coefficient.
Both projected classes are nonzero, complementary, and mutually annihilated.
The same actual nonflat mod-two tensor functor preserves this constructed split
row, although it loses monicity on the original integer doubling map.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.CoprimeScalarModSixProjectors

/-- The original integer-module mod-six object. -/
abbrev modSixModule : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 6)

/-- The original ordered two-three product scalar on the mod-six object. -/
abbrev sixScalar : modSixModule ⟶ modSixModule := ((2 : ℤ) * 3) • 𝟙 modSixModule

/-- The actual product scalar vanishes on the original finite module. -/
lemma sixScalar_zero : sixScalar = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (6 : ℤ) • x = 0
  norm_num [zsmul_eq_mul]

/-- Native kernel lifting retains the original identity under the product projection. -/
def productUnitLift : modSixModule ⟶ kernel sixScalar :=
  kernel.lift sixScalar (𝟙 modSixModule) (by rw [Category.id_comp, sixScalar_zero])

/-- The chosen native product-kernel class comes from the original mod-six unit. -/
def productUnit : kernel sixScalar := productUnitLift.hom (1 : ZMod 6)

/-- The original kernel inclusion reads the chosen product class as one. -/
lemma productUnit_readout : (kernel.ι sixScalar).hom productUnit = (1 : ZMod 6) := by
  have h := congrArg (fun f : modSixModule ⟶ modSixModule => f.hom (1 : ZMod 6))
    (kernel.lift_ι sixScalar (𝟙 modSixModule) (by rw [Category.id_comp, sixScalar_zero]))
  exact h

/-- The chosen native product-kernel class is genuinely nonzero. -/
lemma productUnit_nonzero : productUnit ≠ 0 := by
  intro h
  have hz : (1 : ZMod 6) = 0 := by
    rw [← productUnit_readout, h, map_zero]
  exact (by decide : (1 : ZMod 6) ≠ 0) hz

/-- The actual native two-three product torsion row. -/
abbrev productRow : ShortComplex (ModuleCat ℤ) := scalarProductKernelRow modSixModule 2 3

/-- Primitive Bezout coefficients make the actual native product row short exact. -/
lemma productRow_shortExact : productRow.ShortExact :=
  scalarProductKernelRow_shortExact_of_coprime modSixModule 2 3 (-1) 1 (by decide)

/-- The first original torsion term retains its two-annihilator. -/
lemma firstSupport : (2 : ℤ) • 𝟙 productRow.X₁ = 0 :=
  scalarKernel_annihilator modSixModule 2

/-- The third original torsion term retains its three-annihilator. -/
lemma thirdSupport : (3 : ℤ) • 𝟙 productRow.X₃ = 0 :=
  scalarKernel_annihilator modSixModule 3

/-- The actual first summand projector is computed from the native exact row. -/
def firstProjection : kernel sixScalar ⟶ kernel sixScalar :=
  coprimeScalarFirstProjector productRow productRow_shortExact 2 3 (-1) 1
    firstSupport thirdSupport (by decide)

/-- The actual third summand projector keeps the negative Bezout coefficient. -/
def thirdProjection : kernel sixScalar ⟶ kernel sixScalar :=
  coprimeScalarThirdProjector productRow productRow_shortExact 2 3 (-1) 1
    firstSupport thirdSupport (by decide)

/-- The actual first projection is the scalar three on the product kernel. -/
lemma firstProjection_scalar : firstProjection = (3 : ℤ) • 𝟙 (kernel sixScalar) :=
  coprimeScalarFirstProjector_scalar productRow productRow_shortExact 2 3 (-1) 1
    firstSupport thirdSupport (by decide)

/-- The actual third projection is negative two on the product kernel. -/
lemma thirdProjection_scalar : thirdProjection = (-2 : ℤ) • 𝟙 (kernel sixScalar) :=
  coprimeScalarThirdProjector_scalar productRow productRow_shortExact 2 3 (-1) 1
    firstSupport thirdSupport (by decide)

/-- The first projected product class keeps the original native kernel carrier. -/
def firstClass : kernel sixScalar := firstProjection.hom productUnit

/-- The third projected product class keeps the original native kernel carrier. -/
def thirdClass : kernel sixScalar := thirdProjection.hom productUnit

/-- The first original projected class reads as three under the actual kernel inclusion. -/
lemma firstClass_readout : (kernel.ι sixScalar).hom firstClass = (3 : ZMod 6) := by
  have h : firstProjection ≫ kernel.ι sixScalar = (3 : ℤ) • kernel.ι sixScalar := by
    rw [firstProjection_scalar, Preadditive.zsmul_comp, Category.id_comp]
  have he := congrArg (fun f : kernel sixScalar ⟶ modSixModule => f.hom productUnit) h
  change (kernel.ι sixScalar).hom firstClass =
    (3 : ℤ) • (kernel.ι sixScalar).hom productUnit at he
  rw [productUnit_readout] at he
  norm_num [zsmul_eq_mul] at he
  exact he

/-- The third original projected class reads as four, retaining negative two. -/
lemma thirdClass_readout : (kernel.ι sixScalar).hom thirdClass = (4 : ZMod 6) := by
  have h : thirdProjection ≫ kernel.ι sixScalar = (-2 : ℤ) • kernel.ι sixScalar := by
    rw [thirdProjection_scalar, Preadditive.zsmul_comp, Category.id_comp]
  have he := congrArg (fun f : kernel sixScalar ⟶ modSixModule => f.hom productUnit) h
  change (kernel.ι sixScalar).hom thirdClass =
    (-2 : ℤ) • (kernel.ι sixScalar).hom productUnit at he
  rw [productUnit_readout] at he
  norm_num [zsmul_eq_mul] at he
  exact he

/-- Both actual projected classes are nonzero. -/
lemma projectedClasses_nonzero : firstClass ≠ 0 ∧ thirdClass ≠ 0 := by
  constructor
  · intro h
    have hz : (3 : ZMod 6) = 0 := by rw [← firstClass_readout, h, map_zero]
    exact (by decide : (3 : ZMod 6) ≠ 0) hz
  · intro h
    have hz : (4 : ZMod 6) = 0 := by rw [← thirdClass_readout, h, map_zero]
    exact (by decide : (4 : ZMod 6) ≠ 0) hz

/-- The two actual projected native classes sum to the original product unit. -/
lemma projectedClasses_add : firstClass + thirdClass = productUnit := by
  have h := coprimeScalarProjectors_add productRow productRow_shortExact 2 3 (-1) 1
    firstSupport thirdSupport (by decide)
  exact congrArg (fun f : kernel sixScalar ⟶ kernel sixScalar => f.hom productUnit) h

/-- The computed negative third projection is distinguished from positive two. -/
lemma thirdClass_wrong_positive_value : (kernel.ι sixScalar).hom thirdClass ≠ (2 : ZMod 6) := by
  rw [thirdClass_readout]
  decide

/-- The actual nonflat tensor functor preserves this constructed coprime split row. -/
lemma tensorModTwo_productRow_shortExact :
    (productRow.map MathlibExtTest.MorphismSnakeIntegerTensorLoss.tensorModTwo).ShortExact :=
  coprimeScalarMappedRow_shortExact productRow productRow_shortExact 2 3 (-1) 1
    firstSupport thirdSupport MathlibExtTest.MorphismSnakeIntegerTensorLoss.tensorModTwo (by decide)

/-- Constructed coprime exactness and genuine ordinary tensor loss coexist for the same functor. -/
theorem coprime_positive_and_nonflat_loss :
    (productRow.map MathlibExtTest.MorphismSnakeIntegerTensorLoss.tensorModTwo).ShortExact ∧
      ¬ Mono (MathlibExtTest.MorphismSnakeIntegerTensorLoss.tensorModTwo.map
        MathlibExtTest.MorphismSnakeIntegerBoundary.integerDouble) ∧
      MathlibExtTest.MorphismSnakeIntegerTensorLoss.unitTensor ≠ 0 :=
  ⟨tensorModTwo_productRow_shortExact,
    MathlibExtTest.MorphismSnakeIntegerTensorLoss.tensorDouble_not_mono,
    MathlibExtTest.MorphismSnakeIntegerTensorLoss.unitTensor_ne_zero⟩

end MathlibExtTest.CoprimeScalarModSixProjectors
