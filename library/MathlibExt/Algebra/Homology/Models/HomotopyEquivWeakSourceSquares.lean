/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.HomotopyEquivCoefficientSquares

/-!
# Weak source squares for additive homotopy-model transport

The original chain square may commute only up to a supplied chain homotopy.
An arbitrary additive coefficient functor maps that homotopy, and native
homology identifies its two original compositions. This yields the forward
and inverse source squares for the native image-homology model Isos.

Mixed coefficient/source transport then uses that earned square and ordinary
coefficient naturality. No homology square, model comparison Iso, exactness or
projective image is assumed. The category worlds and the complex shape are
independent, and only the indicated image homologies are required.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uι uC vC uD vD

namespace HomologicalComplex.NativeHomotopyModels

open CategoryTheory CategoryTheory.Category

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

/-- A supplied homotopy on the original chain square earns the forward source
square after an arbitrary additive coefficient. Both image model Isos are the
native Isos of the two actual mapped homotopy equivalences. No desired homology
commutation or preservation of original homology is included in the hypotheses. -/
@[reassoc]
theorem weak_source_hom (a : K ⟶ K') (b : L ⟶ L')
    (h : Homotopy (e.hom ≫ b) (a ≫ e'.hom)) :
    ((F.mapHomotopyEquiv e).toHomologyIso i).hom ≫
      homologyMap ((F.mapHomologicalComplex c).map b) i =
    homologyMap ((F.mapHomologicalComplex c).map a) i ≫
      ((F.mapHomotopyEquiv e').toHomologyIso i).hom := by
  have hh := (F.mapHomotopy h).homologyMap_eq i
  simpa only [Functor.map_comp, homologyMap_comp] using hh

/-- The same weak original square gives the inverse source rectangle of the
two native image-homology model Isos. Cancellation uses the earned first model
Iso and the forward square; no compatible inverse chain square is a premise. -/
@[reassoc]
theorem weak_source_inv (a : K ⟶ K') (b : L ⟶ L')
    (h : Homotopy (e.hom ≫ b) (a ≫ e'.hom)) :
    homologyMap ((F.mapHomologicalComplex c).map b) i ≫
      ((F.mapHomotopyEquiv e').toHomologyIso i).inv =
    ((F.mapHomotopyEquiv e).toHomologyIso i).inv ≫
      homologyMap ((F.mapHomologicalComplex c).map a) i := by
  apply (cancel_epi ((F.mapHomotopyEquiv e).toHomologyIso i).hom).1
  simp only [assoc]
  rw [weak_source_hom_assoc F e e' i a b h]
  simp only [Iso.hom_inv_id, Iso.hom_inv_id_assoc, comp_id]

/-- A strict original model square supplies the required homotopy by the
native equality constructor. Its coefficient homology square therefore uses
the actual chain maps and the native model Isos, with arbitrary shape and
without a coefficient-exactness assumption. -/
@[reassoc]
theorem strict_source_hom (a : K ⟶ K') (b : L ⟶ L')
    (h : e.hom ≫ b = a ≫ e'.hom) :
    ((F.mapHomotopyEquiv e).toHomologyIso i).hom ≫
      homologyMap ((F.mapHomologicalComplex c).map b) i =
    homologyMap ((F.mapHomologicalComplex c).map a) i ≫
      ((F.mapHomotopyEquiv e').toHomologyIso i).hom :=
  weak_source_hom F e e' i a b (Homotopy.ofEq h)

section MixedCoefficient

variable (G : C ⥤ D) [G.Additive]
  [((G.mapHomologicalComplex c).obj K).HasHomology i]
  [((G.mapHomologicalComplex c).obj L).HasHomology i]
  [((G.mapHomologicalComplex c).obj K').HasHomology i]
  [((G.mapHomologicalComplex c).obj L').HasHomology i]

/-- A noninvertible coefficient transformation and a weak original source
square give the mixed forward image-homology rectangle. Its order is the
coefficient map on the old target model followed by the second coefficient's
source map, and on the source side the coefficient map precedes its source map.
The original chain homotopy, rather than the resulting rectangle, is supplied. -/
@[reassoc]
theorem mixed_weak_source_hom (τ : F ⟶ G) (a : K ⟶ K') (b : L ⟶ L')
    (h : Homotopy (e.hom ≫ b) (a ≫ e'.hom)) :
    ((F.mapHomotopyEquiv e).toHomologyIso i).hom ≫
      homologyMap ((τ.mapHomologicalComplex c).app L) i ≫
        homologyMap ((G.mapHomologicalComplex c).map b) i =
    homologyMap ((τ.mapHomologicalComplex c).app K) i ≫
      homologyMap ((G.mapHomologicalComplex c).map a) i ≫
        ((G.mapHomotopyEquiv e').toHomologyIso i).hom := by
  rw [coefficient_hom_assoc F G e i τ, weak_source_hom G e e' i a b h]

/-- Mixed inverse transport uses the arbitrary coefficient transformation
before the second coefficient's original source map on the retained model.
The native inverse model Iso then gives the corresponding source-side order;
both inverses come from actual mapped homotopy equivalences. -/
@[reassoc]
theorem mixed_weak_source_inv (τ : F ⟶ G) (a : K ⟶ K') (b : L ⟶ L')
    (h : Homotopy (e.hom ≫ b) (a ≫ e'.hom)) :
    homologyMap ((τ.mapHomologicalComplex c).app L) i ≫
      homologyMap ((G.mapHomologicalComplex c).map b) i ≫
        ((G.mapHomotopyEquiv e').toHomologyIso i).inv =
    ((F.mapHomotopyEquiv e).toHomologyIso i).inv ≫
      homologyMap ((τ.mapHomologicalComplex c).app K) i ≫
        homologyMap ((G.mapHomologicalComplex c).map a) i := by
  rw [weak_source_inv G e e' i a b h]
  rw [← coefficient_inv_assoc F G e i τ]

end MixedCoefficient

end HomologicalComplex.NativeHomotopyModels
