/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExtTest.Algebra.Homology.UnboundedNativeNilpotentModelMapTests

/-!
# Actual original integer-scalar cochain maps on the unbounded model

Every integer scalar gives an actual retained cochain map and its original full
projection/operator/inclusion map. Native evaluation identifies the retained
map with scalar identity. Native model homology reads the full map as that same
integer scalar on the original retained-module coordinates.

These are original-map and class-characteristic statements, without a scalar
homology action, nonzero image or coefficient-preservation premise.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.UnboundedSplitContractingIntegerBlock

open CategoryTheory CategoryTheory.Category HomologicalComplex

/-- An arbitrary original integer scalar defines an actual cochain map of
the unbounded retained model. Its component is the scalar map of the original
two-coordinate integer module, with zero differential in every degree. -/
def retainedScalarModel (n : ℤ) : retainedComplex ⟶ retainedComplex :=
  retainedOperatorMap (n • 𝟙 retainedModule)

/-- Native additive evaluation identifies the actual retained cochain map
with the scalar identity of the original retained complex. The equality is
valid for negative, zero and positive integer scalars in every degree. -/
theorem retainedScalarModel_eq_scalar (n : ℤ) :
    retainedScalarModel n = n • 𝟙 retainedComplex := by
  apply HomologicalComplex.hom_ext
  intro i
  change n • 𝟙 retainedModule =
    (HomologicalComplex.eval V (.up ℤ) i).map (n • 𝟙 retainedComplex)
  rw [Functor.map_zsmul, Functor.map_id]

/-- The original full scalar map uses the actual retained projection,
integer scalar operator and inclusion. The contracting coordinate pair remains
part of the unbounded source complex; the map is defined before homology. -/
def fullScalarModel (n : ℤ) : fullComplex ⟶ fullComplex :=
  fullOperatorMap (n • 𝟙 retainedModule)

/-- Native full-model homology reads the original scalar operator between
the actual model readout and class unit. This is homology of the concrete
cochain map, rather than an asserted scalar action on a proposed outcome object. -/
theorem fullScalarModel_homology (n i : ℤ) :
    homologyMap (fullScalarModel n) i = fullReadout i ≫ (n • 𝟙 retainedModule) ≫ fullUnit i :=
  fullOperatorMap_homology i (n • 𝟙 retainedModule)

/-- The actual integer class readout multiplies by the original scalar after
native homology of the full map. The class unit/readout identity supplies the
formula uniformly in all unbounded degrees, without a desired class law. -/
theorem fullScalarModel_readout (n i : ℤ) (x : fullComplex.homology i) :
    fullReadout i (homologyMap (fullScalarModel n) i x) = n • fullReadout i x := by
  rw [fullScalarModel_homology]
  change fullReadout i (fullUnit i (n • fullReadout i x)) = n • fullReadout i x
  exact ConcreteCategory.congr_hom (fullUnit_readout i) (n • fullReadout i x)

/-- The zero original integer scalar gives the zero full cochain map.
This is the actual original operator zero law, independent of coefficients
and of the native homology class calculations. -/
theorem fullScalarModel_zero : fullScalarModel 0 = 0 := by
  change fullOperatorMap (0 • 𝟙 retainedModule) = 0
  rw [zero_smul, fullOperatorMap_zero]

end MathlibExtTest.UnboundedSplitContractingIntegerBlock
