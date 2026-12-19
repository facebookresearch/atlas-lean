/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.HomotopyEquivWeakSourceSquares

/-!
# Primitive map tests through both actual homotopy-model endpoints

An original weak source square relates a complex map and its actual retained-
model map. Native coefficient-image model Isos give the two original factor
formulas. Zero, monomorphism and epimorphism are therefore equivalent for their
actual image-homology maps.

The inputs are supplied original homotopy equivalences and a chain homotopy,
not an expected image-homology comparison. Shapes and category worlds remain
arbitrary, with only local image-homology objects and additive coefficients.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uι uC vC uD vD

namespace HomologicalComplex.NativeHomotopyModels

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

variable {ι : Type uι} {c : ComplexShape ι}
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F : C ⥤ D) [F.Additive]
  {K L K' L' : HomologicalComplex C c}
  (e : HomotopyEquiv K L) (e' : HomotopyEquiv K' L') (i : ι)
  [((F.mapHomologicalComplex c).obj K).HasHomology i]
  [((F.mapHomologicalComplex c).obj L).HasHomology i]
  [((F.mapHomologicalComplex c).obj K').HasHomology i]
  [((F.mapHomologicalComplex c).obj L').HasHomology i]

/-- The actual original image-homology map factors through the forward first
model map, retained-model map and inverse second model map. Native model Isos
and the original chain homotopy earn the formula, without a supplied image
comparison, exact coefficient or mapped-projectivity premise. -/
@[reassoc]
theorem weak_source_homology_source_factor (a : K ⟶ K') (b : L ⟶ L')
    (h : Homotopy (e.hom ≫ b) (a ≫ e'.hom)) :
    homologyMap ((F.mapHomologicalComplex c).map a) i =
      ((F.mapHomotopyEquiv e).toHomologyIso i).hom ≫
        homologyMap ((F.mapHomologicalComplex c).map b) i ≫
          ((F.mapHomotopyEquiv e').toHomologyIso i).inv := by
  apply (cancel_mono ((F.mapHomotopyEquiv e').toHomologyIso i).hom).1
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    using (weak_source_hom F e e' i a b h).symm

/-- The actual retained-model homology map has the inverse source-model
factorization in the same original source order. The native endpoint Isos
cancel the earned weak source square; neither compatible inverse chain square
nor an expected retained-map formula is assumed. -/
@[reassoc]
theorem weak_source_homology_target_factor (a : K ⟶ K') (b : L ⟶ L')
    (h : Homotopy (e.hom ≫ b) (a ≫ e'.hom)) :
    homologyMap ((F.mapHomologicalComplex c).map b) i =
      ((F.mapHomotopyEquiv e).toHomologyIso i).inv ≫
        homologyMap ((F.mapHomologicalComplex c).map a) i ≫
          ((F.mapHomotopyEquiv e').toHomologyIso i).hom := by
  apply (cancel_epi ((F.mapHomotopyEquiv e).toHomologyIso i).hom).1
  simpa only [Category.assoc, Iso.hom_inv_id_assoc]
    using weak_source_hom F e e' i a b h

/-- The original native coefficient-homology map is zero precisely when the
actual retained-model map is zero. Both endpoint models are supplied original
HomotopyEquiv data, and native model Isos give cancellation without coefficient
faithfulness, exactness or a desired zero-map comparison premise. -/
theorem weak_source_homology_zero_iff (a : K ⟶ K') (b : L ⟶ L')
    (h : Homotopy (e.hom ≫ b) (a ≫ e'.hom)) :
    homologyMap ((F.mapHomologicalComplex c).map a) i = 0 ↔
      homologyMap ((F.mapHomologicalComplex c).map b) i = 0 := by
  constructor
  · intro ha
    rw [weak_source_homology_target_factor F e e' i a b h, ha, zero_comp, comp_zero]
  · intro hb
    rw [weak_source_homology_source_factor F e e' i a b h, hb, zero_comp, comp_zero]

/-- Monomorphism of the actual original image-homology map is detected on
the retained-model map. The original weak square earns both factor formulas,
and only native endpoint model Isos are canceled; no coefficient reflection
or preservation of original homology is required. -/
theorem weak_source_homology_mono_iff (a : K ⟶ K') (b : L ⟶ L')
    (h : Homotopy (e.hom ≫ b) (a ≫ e'.hom)) :
    Mono (homologyMap ((F.mapHomologicalComplex c).map a) i) ↔
      Mono (homologyMap ((F.mapHomologicalComplex c).map b) i) := by
  constructor
  · intro ha
    letI := ha
    rw [weak_source_homology_target_factor F e e' i a b h]
    infer_instance
  · intro hb
    letI := hb
    rw [weak_source_homology_source_factor F e e' i a b h]
    infer_instance

/-- Epimorphism is detected on the same actual retained-model map. This is
a primitive native homology-map test through earned endpoint model Isos,
valid for arbitrary additive coefficients and local image homology even when
the coefficient fails to preserve monomorphisms or exact sequences. -/
theorem weak_source_homology_epi_iff (a : K ⟶ K') (b : L ⟶ L')
    (h : Homotopy (e.hom ≫ b) (a ≫ e'.hom)) :
    Epi (homologyMap ((F.mapHomologicalComplex c).map a) i) ↔
      Epi (homologyMap ((F.mapHomologicalComplex c).map b) i) := by
  constructor
  · intro ha
    letI := ha
    rw [weak_source_homology_target_factor F e e' i a b h]
    infer_instance
  · intro hb
    letI := hb
    rw [weak_source_homology_source_factor F e e' i a b h]
    infer_instance

end HomologicalComplex.NativeHomotopyModels
