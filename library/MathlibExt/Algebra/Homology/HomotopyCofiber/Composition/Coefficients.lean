/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Composition.DoubleNaturality
public import MathlibExt.Algebra.Homology.HomotopyCofiber.ArrowCoefficientNaturality

/-!
# Additive coefficient maps of the cofiber composition

The middle coefficient chart includes the actual functor composition
law: the coefficient image of α ≫ β is identified with the composite
of the two coefficient images. With this chart, both composition maps
commute with additive coefficients. The computed nullhomotopy also
commutes degree by degree with the two coefficient charts. These are
chain-level identities and require no preservation of homology.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uD vD

namespace HomologicalComplex.CofiberComposition

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {A B E : ChainComplex C ℤ} (α : A ⟶ B) (β : B ⟶ E)
variable (H : C ⥤ D) [H.Additive]
local notation "FH" => H.mapHomologicalComplex (.down ℤ)

/-- The middle coefficient chart transports the actual functor composition equality. -/
def compositeCoefficientIso :
    FH.obj (homotopyCofiber (α ≫ β)) ≅ homotopyCofiber (FH.map α ≫ FH.map β) :=
  homotopyCofiber.mapHomologicalComplexObjIso (α ≫ β) H ≪≫
    homotopyCofiber.mapArrowIso (FH.map (α ≫ β)) (FH.map α ≫ FH.map β)
      (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩)
      (Arrow.isoMk (Iso.refl _) (Iso.refl _) (by simp))

/-- The first composition map commutes with the actual middle coefficient chart. -/
@[reassoc] theorem first_coefficients :
    FH.map (first α β) ≫ (compositeCoefficientIso α β H).hom =
      (homotopyCofiber.mapHomologicalComplexObjIso α H).hom ≫
        first (FH.map α) (FH.map β) := by
  unfold compositeCoefficientIso first
  rw [Iso.trans_hom, ← Category.assoc]
  rw [HomologicalComplex.CofiberCoefficients.cofiberCoefficientIso_arrow_naturality
    (H := H) (φ := α) (ψ := α ≫ β) (firstSquare α β)]
  rw [Category.assoc]
  congr 1
  unfold homotopyCofiber.mapArrowIso
  rw [← homotopyCofiber.mapArrowHom_comp]
  congr 1
  apply Arrow.hom_ext <;> simp [firstSquare]

/-- The second composition map commutes with the same middle coefficient chart. -/
@[reassoc] theorem second_coefficients :
    (compositeCoefficientIso α β H).hom ≫ second (FH.map α) (FH.map β) =
      FH.map (second α β) ≫ (homotopyCofiber.mapHomologicalComplexObjIso β H).hom := by
  unfold compositeCoefficientIso second
  rw [Iso.trans_hom, Category.assoc]
  rw [HomologicalComplex.CofiberCoefficients.cofiberCoefficientIso_arrow_naturality
    (H := H) (φ := α ≫ β) (ψ := β) (secondSquare α β)]
  congr 1
  unfold homotopyCofiber.mapArrowIso
  rw [← homotopyCofiber.mapArrowHom_comp]
  congr 1
  apply Arrow.hom_ext <;> simp [secondSquare]

private theorem coefficient_inlX (i j : ℤ)
    (hji : (ComplexShape.down ℤ).Rel j i) :
    H.map (homotopyCofiber.inlX α i j hji) ≫
      (homotopyCofiber.mapHomologicalComplexObjIso α H).hom.f j =
        homotopyCofiber.inlX (FH.map α) i j hji := by
  let e := homotopyCofiber.mapHomologicalComplexObjXIso α H j
  change H.map (homotopyCofiber.inlX α i j hji) ≫ e.hom = _
  apply (cancel_mono e.inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (homotopyCofiber.inlX_mapHomologicalComplexObjXIso_inv α H i j hji).symm

private theorem coefficient_sndX (i : ℤ) :
    H.map (homotopyCofiber.sndX α i) =
      (homotopyCofiber.mapHomologicalComplexObjIso α H).hom.f i ≫
        homotopyCofiber.sndX (FH.map α) i := by
  let e := homotopyCofiber.mapHomologicalComplexObjXIso α H i
  change H.map (homotopyCofiber.sndX α i) = e.hom ≫ _
  apply (cancel_epi e.inv).1
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hp : (ComplexShape.down ℤ).Rel i (i - 1) := by
    simp [ComplexShape.down_Rel]
  apply homotopyCofiber.ext_from_X (FH.map α) (i - 1) i hp
  · rw [← Category.assoc, homotopyCofiber.inlX_mapHomologicalComplexObjXIso_inv,
      ← H.map_comp, homotopyCofiber.inlX_sndX, H.map_zero,
      homotopyCofiber.inlX_sndX]
  · rw [← Category.assoc, homotopyCofiber.inrX_mapHomologicalComplexObjXIso_inv,
      ← H.map_comp, homotopyCofiber.inrX_sndX, H.map_id,
      homotopyCofiber.inrX_sndX]

/-- The computed nullhomotopy is natural under every additive coefficient functor. -/
@[reassoc] theorem homotopyComponent_coefficients (i j : ℤ) :
    H.map (homotopyComponent α β i j) ≫
      (homotopyCofiber.mapHomologicalComplexObjIso β H).hom.f j =
    (homotopyCofiber.mapHomologicalComplexObjIso α H).hom.f i ≫
      homotopyComponent (FH.map α) (FH.map β) i j := by
  by_cases hji : (ComplexShape.down ℤ).Rel j i
  · rw [homotopyComponent_adjacent _ _ _ _ hji,
      homotopyComponent_adjacent _ _ _ _ hji,
      H.map_comp, Category.assoc, coefficient_inlX,
      coefficient_sndX, Category.assoc]
  · rw [homotopyComponent_zero _ _ _ _ hji,
      homotopyComponent_zero _ _ _ _ hji, H.map_zero,
      Limits.zero_comp, Limits.comp_zero]

/-- The preserved double-cofiber equivalence gives the mapped zero-composition identity. -/
theorem mapped_first_second_homology_zero (i : ℤ) :
    homologyMap (FH.map (first α β)) i ≫ homologyMap (FH.map (second α β)) i = 0 := by
  rw [← homologyMap_comp, ← FH.map_comp]
  have h := H.mapHomotopy (firstSecondNullHomotopy α β)
  simpa only [Functor.map_zero, homologyMap_zero] using h.homologyMap_eq i

end HomologicalComplex.CofiberComposition
