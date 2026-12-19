/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import Mathlib.Algebra.Homology.Homotopy

/-!
# Coefficient squares for actual homotopy-equivalent models

An additive coefficient functor maps a supplied homotopy equivalence to the
native mapped homotopy equivalence. Its image homology Iso is the existing
`HomotopyEquiv.toHomologyIso`. Arbitrary coefficient transformations give the
forward and inverse model squares by naturality on the two original chain maps.

The source category is only preadditive. The indicated image homologies are
supplied locally, so the coefficient functors need not preserve homology,
finite limits, finite colimits or the source model's projectivity. The index
type and complex shape are arbitrary. No new model or comparison Iso is defined.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uι uC vC uD vD

namespace HomologicalComplex.NativeHomotopyModels

open CategoryTheory CategoryTheory.Category

variable {ι : Type uι} {c : ComplexShape ι}
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {K L : HomologicalComplex C c}
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  (e : HomotopyEquiv K L) (i : ι)
  [((F.mapHomologicalComplex c).obj K).HasHomology i]
  [((F.mapHomologicalComplex c).obj L).HasHomology i]
  [((G.mapHomologicalComplex c).obj K).HasHomology i]
  [((G.mapHomologicalComplex c).obj L).HasHomology i]

/-- An arbitrary coefficient transformation commutes with the forward native
homology Iso of the actual mapped homotopy equivalence. The components are
evaluated on the original model complexes, and naturality uses `e.hom` itself.
Only additivity and the four indicated image homologies are required. -/
@[reassoc]
theorem coefficient_hom (τ : F ⟶ G) :
    ((F.mapHomotopyEquiv e).toHomologyIso i).hom ≫
      homologyMap ((τ.mapHomologicalComplex c).app L) i =
    homologyMap ((τ.mapHomologicalComplex c).app K) i ≫
      ((G.mapHomotopyEquiv e).toHomologyIso i).hom := by
  have h := congrArg (fun f => homologyMap f i)
    ((τ.mapHomologicalComplex c).naturality e.hom)
  simpa only [homologyMap_comp] using h

/-- The inverse native image-homology Iso gives the coefficient square on the
original inverse chain map `e.inv`. Invertibility is earned from the supplied
homotopy equivalence; the coefficient transformation may be noninvertible and
neither functor is assumed to preserve original homology. -/
@[reassoc]
theorem coefficient_inv (τ : F ⟶ G) :
    ((F.mapHomotopyEquiv e).toHomologyIso i).inv ≫
      homologyMap ((τ.mapHomologicalComplex c).app K) i =
    homologyMap ((τ.mapHomologicalComplex c).app L) i ≫
      ((G.mapHomotopyEquiv e).toHomologyIso i).inv := by
  have h := congrArg (fun f => homologyMap f i)
    ((τ.mapHomologicalComplex c).naturality e.inv)
  simpa only [homologyMap_comp] using h

section SuccessiveCoefficients

variable (H : C ⥤ D) [H.Additive]
  [((H.mapHomologicalComplex c).obj K).HasHomology i]
  [((H.mapHomologicalComplex c).obj L).HasHomology i]

/-- Two successive arbitrary coefficient transformations give the original
forward model square in their stated order. The middle coefficient image only
needs its indicated homology objects; exactness and a desired final square are
not premises, and all three native model homology Isos retain their maps. -/
@[reassoc]
theorem coefficient_comp_hom (τ : F ⟶ G) (υ : G ⟶ H) :
    ((F.mapHomotopyEquiv e).toHomologyIso i).hom ≫
      homologyMap ((τ.mapHomologicalComplex c).app L) i ≫
        homologyMap ((υ.mapHomologicalComplex c).app L) i =
    homologyMap ((τ.mapHomologicalComplex c).app K) i ≫
      homologyMap ((υ.mapHomologicalComplex c).app K) i ≫
        ((H.mapHomotopyEquiv e).toHomologyIso i).hom := by
  rw [coefficient_hom_assoc F G e i τ, coefficient_hom G H e i υ]

/-- Successive coefficient transformations commute with the actual inverse
model homology map in the same coefficient order. This is the two original
inverse-map squares, without a supplied coefficient inverse or any comparison
between homology of the source model and its arbitrary coefficient image. -/
@[reassoc]
theorem coefficient_comp_inv (τ : F ⟶ G) (υ : G ⟶ H) :
    ((F.mapHomotopyEquiv e).toHomologyIso i).inv ≫
      homologyMap ((τ.mapHomologicalComplex c).app K) i ≫
        homologyMap ((υ.mapHomologicalComplex c).app K) i =
    homologyMap ((τ.mapHomologicalComplex c).app L) i ≫
      homologyMap ((υ.mapHomologicalComplex c).app L) i ≫
        ((H.mapHomotopyEquiv e).toHomologyIso i).inv := by
  rw [coefficient_inv_assoc F G e i τ, coefficient_inv G H e i υ]

end SuccessiveCoefficients

end HomologicalComplex.NativeHomotopyModels
