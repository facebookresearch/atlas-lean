/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.SignedChainIso
public import MathlibExt.Algebra.Homology.AugmentedRows.CoefficientNaturality

/-!
# Additive coefficients and the signed cofiber chain isomorphism

An additive functor maps the signed chain isomorphism. Composing with
the cofiber comparison for additive functors gives a chain isomorphism
from the image of the augmented total to the cofiber of the mapped
augmentation. Its degree charts are the previously constructed
coefficient degree charts and are natural under arbitrary coefficient
transformations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂.NatRowAugmentation

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  (P : ChainComplex (ChainComplex C ℤ) ℕ) (A : ChainComplex C ℤ)
  (ε : P.X 0 ⟶ A) (hε : P.d 1 0 ≫ ε = 0)
  [(originalBicomplex P).HasTotal (ComplexShape.down ℤ)]
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal P).X (n - 1)) (A.X n)]
  (H : C ⥤ D) [H.Additive]

/-- The coefficient chain isomorphism uses the cofiber comparison for additive functors. -/
def coefficientChainIso :
    (H.mapHomologicalComplex (ComplexShape.down ℤ)).obj (augmentedTotal P A ε hε) ≅
      mappedCofiber P A ε hε H :=
  (H.mapHomologicalComplex (ComplexShape.down ℤ)).mapIso (chainIso P A ε hε) ≪≫
    HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjIso
      (totalAugmentation P A ε hε) H

/-- The forward component is the coefficient degree chart. -/
@[simp]
theorem coefficientChainIso_hom_f (n : ℤ) :
    (coefficientChainIso P A ε hε H).hom.f n =
      (coefficientDegreeIso P A ε hε H n).hom := by
  change H.map ((chainIso P A ε hε).hom.f n) ≫
    (HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjXIso
      (totalAugmentation P A ε hε) H n).hom = _
  rw [chainIso_hom_f, coefficientDegreeIso_hom]

/-- The inverse component is the inverse coefficient degree chart. -/
@[simp]
theorem coefficientChainIso_inv_f (n : ℤ) :
    (coefficientChainIso P A ε hε H).inv.f n =
      (coefficientDegreeIso P A ε hε H n).inv := by
  change (HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjXIso
    (totalAugmentation P A ε hε) H n).inv ≫
      H.map ((chainIso P A ε hε).inv.f n) = _
  rw [chainIso_inv_f, coefficientDegreeIso_inv]

/-- The mapped target inclusion corresponds to the mapped cofiber target inclusion. -/
@[reassoc]
theorem map_targetInclusionChainMap_coefficientChainIso_hom :
    (H.mapHomologicalComplex (ComplexShape.down ℤ)).map
        (targetInclusionChainMap P A ε hε) ≫ (coefficientChainIso P A ε hε H).hom =
      HomologicalComplex.homotopyCofiber.inr (mappedAugmentation P A ε hε H) := by
  apply HomologicalComplex.hom_ext
  intro n
  change H.map (targetInclusion P A ε hε n) ≫
      (coefficientChainIso P A ε hε H).hom.f n = _
  rw [coefficientChainIso_hom_f, map_targetInclusion_coefficientDegreeIso_hom]
  rfl

variable {H} {K L : C ⥤ D} [K.Additive] [L.Additive]

/-- The forward coefficient chain isomorphism is natural under any coefficient map. -/
@[reassoc]
theorem coefficientChainIso_hom_naturality (θ : H ⟶ K) :
    (θ.mapHomologicalComplex (ComplexShape.down ℤ)).app (augmentedTotal P A ε hε) ≫
        (coefficientChainIso P A ε hε K).hom =
      (coefficientChainIso P A ε hε H).hom ≫ coefficientCofiberMap P A ε hε θ := by
  apply HomologicalComplex.hom_ext
  intro n
  change θ.app ((augmentedTotal P A ε hε).X n) ≫
      (coefficientChainIso P A ε hε K).hom.f n =
    (coefficientChainIso P A ε hε H).hom.f n ≫
      (coefficientCofiberMap P A ε hε θ).f n
  rw [coefficientChainIso_hom_f, coefficientChainIso_hom_f]
  exact coefficientDegreeIso_naturality P A ε hε θ n

/-- The inverse coefficient chain isomorphism is natural under the same coefficient map. -/
@[reassoc]
theorem coefficientChainIso_inv_naturality (θ : H ⟶ K) :
    coefficientCofiberMap P A ε hε θ ≫ (coefficientChainIso P A ε hε K).inv =
      (coefficientChainIso P A ε hε H).inv ≫
        (θ.mapHomologicalComplex (ComplexShape.down ℤ)).app (augmentedTotal P A ε hε) := by
  apply (cancel_epi (coefficientChainIso P A ε hε H).hom).1
  rw [← coefficientChainIso_hom_naturality_assoc]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

/-- Consecutive coefficient transformations respect the chain comparison in their given order. -/
theorem coefficientChainIso_hom_composition (θ : H ⟶ K) (κ : K ⟶ L) :
    (θ.mapHomologicalComplex (ComplexShape.down ℤ)).app (augmentedTotal P A ε hε) ≫
        (coefficientChainIso P A ε hε K).hom ≫ coefficientCofiberMap P A ε hε κ =
      (coefficientChainIso P A ε hε H).hom ≫ coefficientCofiberMap P A ε hε (θ ≫ κ) := by
  rw [← Category.assoc, coefficientChainIso_hom_naturality, Category.assoc,
    ← coefficientCofiberMap_comp]

end HomologicalComplex₂.NatRowAugmentation
