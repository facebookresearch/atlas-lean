/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.HomotopyEquivCoefficientSquares
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Native complex-composition comparison on homotopy-equivalent models

The existing native complex comparison for `Iso.refl (F ⋙ G)` identifies two
successive coefficient images with the composite coefficient image. Applying
homology to its original naturality square gives the forward and inverse squares
for the native homology Isos of the actual mapped homotopy equivalences.

The target category is abelian so the indicated image homologies exist. Neither
coefficient is assumed to preserve original homology. No new chain-comparison
Iso or model-homology Iso is constructed, and the complex shape is arbitrary.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uι uC vC uD vD uE vE

namespace HomologicalComplex.NativeHomotopyModels

open CategoryTheory CategoryTheory.Category

variable {ι : Type uι} {c : ComplexShape ι}
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
  {K L : HomologicalComplex C c} (e : HomotopyEquiv K L) (i : ι)

/-- The forward native homology Iso of the twice-mapped model equivalence
commutes with the original native complex-composition comparison. Both model
maps are the actual coefficient images of `e.hom`; only additivity is needed,
with arbitrary shape and independent source/intermediate/target worlds. -/
@[reassoc]
theorem functor_composition_hom :
    ((G.mapHomotopyEquiv (F.mapHomotopyEquiv e)).toHomologyIso i).hom ≫
      homologyMap ((Functor.mapHomologicalComplexCompIso (F := F) (G := G)
        (Iso.refl (F ⋙ G)) c).hom.app L) i =
    homologyMap ((Functor.mapHomologicalComplexCompIso (F := F) (G := G)
      (Iso.refl (F ⋙ G)) c).hom.app K) i ≫
        (((F ⋙ G).mapHomotopyEquiv e).toHomologyIso i).hom := by
  have h := congrArg (fun f => homologyMap f i)
    ((Functor.mapHomologicalComplexCompIso (F := F) (G := G) (Iso.refl (F ⋙ G)) c).hom.naturality e.hom)
  simpa only [homologyMap_comp] using h

/-- The native complex-composition comparison gives the corresponding inverse
model-homology square on the original inverse chain map `e.inv`. Its inverse
is earned by native mapped homotopy equivalence, with no exactness or supplied
comparison-outcome premise on either coefficient functor. -/
@[reassoc]
theorem functor_composition_inv :
    ((G.mapHomotopyEquiv (F.mapHomotopyEquiv e)).toHomologyIso i).inv ≫
      homologyMap ((Functor.mapHomologicalComplexCompIso (F := F) (G := G)
        (Iso.refl (F ⋙ G)) c).hom.app K) i =
    homologyMap ((Functor.mapHomologicalComplexCompIso (F := F) (G := G)
      (Iso.refl (F ⋙ G)) c).hom.app L) i ≫
        (((F ⋙ G).mapHomotopyEquiv e).toHomologyIso i).inv := by
  have h := congrArg (fun f => homologyMap f i)
    ((Functor.mapHomologicalComplexCompIso (F := F) (G := G) (Iso.refl (F ⋙ G)) c).hom.naturality e.inv)
  simpa only [homologyMap_comp] using h

/-- The forward model square can be read in the reverse native comparison
direction. Cancellation uses the actual homology image of its original chain
Iso, so neither a chosen inverse reader nor a preservation-of-homology class is
assumed on the first or second coefficient. -/
@[reassoc]
theorem functor_composition_inverse_comparison_hom :
    (((F ⋙ G).mapHomotopyEquiv e).toHomologyIso i).hom ≫
      homologyMap ((Functor.mapHomologicalComplexCompIso (F := F) (G := G)
        (Iso.refl (F ⋙ G)) c).inv.app L) i =
    homologyMap ((Functor.mapHomologicalComplexCompIso (F := F) (G := G)
      (Iso.refl (F ⋙ G)) c).inv.app K) i ≫
        ((G.mapHomotopyEquiv (F.mapHomotopyEquiv e)).toHomologyIso i).hom := by
  have h := congrArg (fun f => homologyMap f i)
    ((Functor.mapHomologicalComplexCompIso (F := F) (G := G) (Iso.refl (F ⋙ G)) c).inv.naturality e.hom)
  simpa only [homologyMap_comp] using h

/-- The reverse complex-composition comparison also commutes with the original
inverse model chain map. The formula retains both actual native inverse maps;
it is valid for arbitrary additive coefficients on unbounded or otherwise
unrestricted complexes of the given shape. -/
@[reassoc]
theorem functor_composition_inverse_comparison_inv :
    (((F ⋙ G).mapHomotopyEquiv e).toHomologyIso i).inv ≫
      homologyMap ((Functor.mapHomologicalComplexCompIso (F := F) (G := G)
        (Iso.refl (F ⋙ G)) c).inv.app K) i =
    homologyMap ((Functor.mapHomologicalComplexCompIso (F := F) (G := G)
      (Iso.refl (F ⋙ G)) c).inv.app L) i ≫
        ((G.mapHomotopyEquiv (F.mapHomotopyEquiv e)).toHomologyIso i).inv := by
  have h := congrArg (fun f => homologyMap f i)
    ((Functor.mapHomologicalComplexCompIso (F := F) (G := G) (Iso.refl (F ⋙ G)) c).inv.naturality e.inv)
  simpa only [homologyMap_comp] using h

end HomologicalComplex.NativeHomotopyModels
