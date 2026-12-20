/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Composition.Coefficients
public import MathlibExt.Algebra.Homology.HomotopyCofiber.LocalHomology
public import MathlibExtTest.Algebra.Homology.CofiberIntegerTensorLocalLoss

/-!
# Tensor loss in the double-cofiber composition

The original doubling map and its right-tensor functor with ZMod2 are
reused from the `CofiberIntegerTensorLocalLoss`. The double cofiber
of the first composition map has zero original degree-one homology,
by its computed homotopy equivalence with the original cofiber. After
tensoring, the same double cofiber has nonzero degree-one homology.
The comparison failure is therefore present in this constructive
composition family, although additive coefficients preserve the
double-cofiber homotopy equivalence itself.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.CofiberCompositionIntegerTensorLoss

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.CofiberComposition CofiberIntegerTensorLocalLoss

/-- The original double cofiber uses the actual pair of integer doubling maps. -/
abbrev originalDouble : ChainComplex C ℤ := homotopyCofiber (first arrow arrow)

/-- The original double-cofiber projection gives its actual homotopy equivalence. -/
def originalDoubleEquiv : HomotopyEquiv originalDouble (homotopyCofiber arrow) :=
  doubleHomotopyEquiv arrow arrow

/-- Its original degree-one homology vanishes by the original cofiber calculation. -/
theorem originalDouble_homology_one_zero : IsZero (originalDouble.homology 1) :=
  (Iso.isZero_iff (projectionHomologyIso arrow arrow 1)).2 original_cofiber_homology_one_zero

/-- The tensor image of the double cofiber is the same fixed coefficient functor image. -/
abbrev mappedDouble : ChainComplex C ℤ := (H.mapHomologicalComplex (.down ℤ)).obj originalDouble

/-- The mapped projection chart and native coefficient chart reach the actual mapped cofiber. -/
def mappedDoubleHomologyIso :
    mappedDouble.homology 1 ≅
      (homotopyCofiber ((H.mapHomologicalComplex (.down ℤ)).map arrow)).homology 1 :=
  mappedProjectionHomologyIso arrow arrow H 1 ≪≫
    (homologyFunctor C (.down ℤ) 1).mapIso
      (homotopyCofiber.mapHomologicalComplexObjIso arrow H)

/-- Tensoring produces a nonzero degree-one class in the actual double cofiber. -/
theorem mappedDouble_homology_one_not_isZero : ¬ IsZero (mappedDouble.homology 1) := by
  intro h
  exact mapped_cofiber_homology_one_not_isZero ((Iso.isZero_iff mappedDoubleHomologyIso).1 h)

/-- The original and tensor-image degree-one homology have genuinely different zero behavior. -/
theorem double_cofiber_tensor_loss :
    IsZero (originalDouble.homology 1) ∧ ¬ IsZero (mappedDouble.homology 1) :=
  ⟨originalDouble_homology_one_zero, mappedDouble_homology_one_not_isZero⟩

/-- The original local homology comparison is therefore not preserved by this tensor functor. -/
theorem not_preserves_double_degree_one :
    ¬ H.PreservesLeftHomologyOf (originalDouble.sc 1) := by
  intro h
  letI := h
  have hz : IsZero ((homotopyCofiber
      ((H.mapHomologicalComplex (.down ℤ)).map (first arrow arrow))).homology 1) :=
    HomologicalComplex.CofiberCoefficients.isZero_mapped_homology_of_isZero
      (H := H) (φ := first arrow arrow) 1 originalDouble_homology_one_zero
  let e := (homologyFunctor C (.down ℤ) 1).mapIso
    (homotopyCofiber.mapHomologicalComplexObjIso (first arrow arrow) H)
  exact mappedDouble_homology_one_not_isZero ((Iso.isZero_iff e).2 hz)

/-- The native tensor functor still preserves the constructed deformation equivalence. -/
def mappedDoubleEquiv :
    HomotopyEquiv mappedDouble
      ((H.mapHomologicalComplex (.down ℤ)).obj (homotopyCofiber arrow)) :=
  H.mapHomotopyEquiv originalDoubleEquiv

/-- The nonexact tensor functor preserves this actual equivalence while losing local homology. -/
theorem tensor_equivalence_and_loss :
    Nonempty (HomotopyEquiv mappedDouble
      ((H.mapHomologicalComplex (.down ℤ)).obj (homotopyCofiber arrow))) ∧
      ¬ H.PreservesLeftHomologyOf (originalDouble.sc 1) :=
  ⟨⟨mappedDoubleEquiv⟩, not_preserves_double_degree_one⟩

end MathlibExtTest.CofiberCompositionIntegerTensorLoss
