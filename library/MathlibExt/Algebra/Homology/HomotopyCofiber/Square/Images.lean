/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCofiber
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additive images of native homotopy cofibers

An additive functor preserves the binary biproducts used in a homotopy
cofiber. The image cofiber therefore exists using only the corresponding
source biproducts. The comparison and its coordinates below are the native
cofiber constructions with these image instances supplied explicitly.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD w

namespace HomologicalComplex.CofiberSquare

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D]
variable {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
variable (H : C ⥤ D) [H.Additive]
variable {K L : HomologicalComplex C c} (φ : K ⟶ L)
variable [HasHomotopyCofiber φ]

/-- The image pairs used by the mapped arrow have their native binary biproducts. -/
@[instance_reducible]
def mappedCofiberData : HasHomotopyCofiber ((H.mapHomologicalComplex c).map φ) where
  hasBinaryBiproduct i j hij := by
    change HasBinaryBiproduct (H.obj (K.X j)) (H.obj (L.X i))
    haveI := HasHomotopyCofiber.hasBinaryBiproduct φ i j hij
    haveI : PreservesBinaryBiproducts H := preservesBinaryBiproducts_of_preservesBiproducts H
    exact Functor.hasBinaryBiproduct_of_preserves H (K.X j) (L.X i)

attribute [local instance] mappedCofiberData

/-- The native cofiber of the mapped arrow, with the image biproduct data supplied. -/
abbrev mappedCofiber : HomologicalComplex D c :=
  homotopyCofiber ((H.mapHomologicalComplex c).map φ)

/-- The native additive comparison with the cofiber of the mapped arrow. -/
def coefficientIso :
    (H.mapHomologicalComplex c).obj (homotopyCofiber φ) ≅ mappedCofiber H φ :=
  homotopyCofiber.mapHomologicalComplexObjIso φ H

/-- The shifted source coordinate of the mapped cofiber. -/
abbrev mappedInlX (i j : ι) (hji : c.Rel j i) :
    H.obj (K.X i) ⟶ (mappedCofiber H φ).X j :=
  homotopyCofiber.inlX ((H.mapHomologicalComplex c).map φ) i j hji

/-- The target coordinate of the mapped cofiber. -/
abbrev mappedInrX (j : ι) : H.obj (L.X j) ⟶ (mappedCofiber H φ).X j :=
  homotopyCofiber.inrX ((H.mapHomologicalComplex c).map φ) j

/-- The shifted source projection of the mapped cofiber. -/
abbrev mappedFstX (j i : ι) (hji : c.Rel j i) :
    (mappedCofiber H φ).X j ⟶ H.obj (K.X i) :=
  homotopyCofiber.fstX ((H.mapHomologicalComplex c).map φ) j i hji

/-- The target projection of the mapped cofiber. -/
abbrev mappedSndX (j : ι) : (mappedCofiber H φ).X j ⟶ H.obj (L.X j) :=
  homotopyCofiber.sndX ((H.mapHomologicalComplex c).map φ) j

/-- The target inclusion into the mapped cofiber. -/
abbrev mappedInr : (H.mapHomologicalComplex c).obj L ⟶ mappedCofiber H φ :=
  homotopyCofiber.inr ((H.mapHomologicalComplex c).map φ)

end HomologicalComplex.CofiberSquare
