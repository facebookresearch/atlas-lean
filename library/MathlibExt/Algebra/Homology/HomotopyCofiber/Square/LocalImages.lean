/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Images
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Cofiber existence from precisely local image biproducts

Zero-morphism preservation forms the mapped original complexes. Preservation of each
actual cofiber pair supplies the target binary biproduct. This constructor supplies
only native cofiber existence data; the signed-complex comparison keeps its existing
additive hypotheses.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD w

namespace HomologicalComplex.CofiberSquare

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {K L : HomologicalComplex C c}

/-- Precisely local preservation of the original cofiber pairs supplies image cofiber data. -/
@[instance_reducible]
def mappedCofiberDataOfLocalPreservation (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (φ : K ⟶ L) [HasHomotopyCofiber φ]
    (hpairs : ∀ i j, c.Rel i j → PreservesBinaryBiproduct (K.X j) (L.X i) F) :
    HasHomotopyCofiber ((F.mapHomologicalComplex c).map φ) where
  hasBinaryBiproduct i j hij := by
    change HasBinaryBiproduct (F.obj (K.X j)) (F.obj (L.X i))
    haveI := HasHomotopyCofiber.hasBinaryBiproduct φ i j hij
    letI := hpairs i j hij
    exact Functor.hasBinaryBiproduct_of_preserves F (K.X j) (L.X i)

/-- Additive coefficients specialize the same native local-pair existence constructor. -/
@[instance_reducible]
def mappedCofiberDataOfAdditive (F : C ⥤ D) [F.Additive]
    (φ : K ⟶ L) [HasHomotopyCofiber φ] :
    HasHomotopyCofiber ((F.mapHomologicalComplex c).map φ) :=
  mappedCofiberDataOfLocalPreservation F φ (fun i j hij => by
    haveI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
    infer_instance)

/-- The local-pair constructor retains the existing additive cofiber existence evidence. -/
lemma mappedCofiberDataOfLocalPreservation_eq_mappedCofiberData
    (F : C ⥤ D) [F.Additive] (φ : K ⟶ L) [HasHomotopyCofiber φ]
    (hpairs : ∀ i j, c.Rel i j → PreservesBinaryBiproduct (K.X j) (L.X i) F) :
    mappedCofiberDataOfLocalPreservation F φ hpairs = mappedCofiberData F φ := rfl

/-- The additive specialization agrees with the existing published existence producer. -/
lemma mappedCofiberDataOfAdditive_eq_mappedCofiberData
    (F : C ⥤ D) [F.Additive] (φ : K ⟶ L) [HasHomotopyCofiber φ] :
    mappedCofiberDataOfAdditive F φ = mappedCofiberData F φ := rfl

end HomologicalComplex.CofiberSquare
