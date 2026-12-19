/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.HomotopyEquivCoefficientSquares

/-!
# Choice coherence of actual additive homotopy-model readers

Two supplied model equivalences with homotopic original forward maps induce
the same native image-homology Iso under every additive coefficient. Equality
of the inverse readers follows from the native Iso, so it is not a separate
compatibility assumption. This also identifies the coefficient squares of
the two choices, without choosing a preferred global model.

All shapes and category worlds are arbitrary. Only the original chain homotopy
and the indicated image homologies are supplied; coefficients need not preserve
original homology, be exact or map the model to projective/injective objects.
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
  (F : C ⥤ D) [F.Additive]
  (e e' : HomotopyEquiv K L) (i : ι)
  [((F.mapHomologicalComplex c).obj K).HasHomology i]
  [((F.mapHomologicalComplex c).obj L).HasHomology i]

/-- An actual original forward-map homotopy identifies the two native image
homology Isos of the supplied model equivalences. Additivity transports that
homotopy, and Iso extensionality needs no homotopy or equality of the two
inverse chain maps to be supplied separately. -/
theorem modelIso_eq_of_forward_homotopy (h : Homotopy e.hom e'.hom) :
    (F.mapHomotopyEquiv e).toHomologyIso i =
      (F.mapHomotopyEquiv e').toHomologyIso i := by
  apply Iso.ext
  exact (F.mapHomotopy h).homologyMap_eq i

/-- The inverse image-homology readers agree whenever the actual original
forward model maps are homotopic. This is a consequence of equality of the
earned native Isos, with no chosen inverse-map condition or faithful
coefficient functor included in the hypotheses. -/
theorem modelIso_inv_eq_of_forward_homotopy (h : Homotopy e.hom e'.hom) :
    ((F.mapHomotopyEquiv e).toHomologyIso i).inv =
      ((F.mapHomotopyEquiv e').toHomologyIso i).inv :=
  congrArg Iso.inv (modelIso_eq_of_forward_homotopy F e e' i h)

/-- A strict original equality of forward model chain maps is enough to
identify the two native image-homology Isos. The equality is used only to
construct the native chain homotopy, so no equality of homology outcomes is
assumed and no model-selection factory is introduced. -/
theorem modelIso_eq_of_forward_eq (h : e.hom = e'.hom) :
    (F.mapHomotopyEquiv e).toHomologyIso i =
      (F.mapHomotopyEquiv e').toHomologyIso i :=
  modelIso_eq_of_forward_homotopy F e e' i (Homotopy.ofEq h)

section TwoCoefficients

variable (G : C ⥤ D) [G.Additive]
  [((G.mapHomologicalComplex c).obj K).HasHomology i]
  [((G.mapHomologicalComplex c).obj L).HasHomology i]

/-- The arbitrary coefficient square is independent of the supplied forward-
homotopic model choice. Both endpoint native Isos agree by the original chain
homotopy; the actual transformation still acts at the original complex models,
with no invertibility or original-homology preservation premise. -/
@[reassoc]
theorem coefficient_hom_of_forward_choice (τ : F ⟶ G)
    (h : Homotopy e.hom e'.hom) :
    ((F.mapHomotopyEquiv e).toHomologyIso i).hom ≫
      homologyMap ((τ.mapHomologicalComplex c).app L) i =
    homologyMap ((τ.mapHomologicalComplex c).app K) i ≫
      ((G.mapHomotopyEquiv e').toHomologyIso i).hom := by
  rw [← modelIso_eq_of_forward_homotopy G e e' i h]
  exact coefficient_hom F G e i τ

/-- The inverse coefficient square is independent of the same actual original
forward-map homotopy. The inverse model readers are earned native inverses;
neither inverse chain-map homotopy nor a proposed coefficient comparison Iso
is an input to this two-coefficient formula. -/
@[reassoc]
theorem coefficient_inv_of_forward_choice (τ : F ⟶ G)
    (h : Homotopy e.hom e'.hom) :
    ((F.mapHomotopyEquiv e).toHomologyIso i).inv ≫
      homologyMap ((τ.mapHomologicalComplex c).app K) i =
    homologyMap ((τ.mapHomologicalComplex c).app L) i ≫
      ((G.mapHomotopyEquiv e').toHomologyIso i).inv := by
  rw [← modelIso_eq_of_forward_homotopy G e e' i h]
  exact coefficient_inv F G e i τ

end TwoCoefficients

end HomologicalComplex.NativeHomotopyModels
