import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.EpiMono

/-!
# Reflection by the actual isomorphic chart maps

If \(e_K:U\cong X\) and \(e_C:Y\cong V\) are actual chart isomorphisms, then a morphism
\(f:X\to Y\) is transported to \(e_K.hom\gg f\gg e_C.hom\). Native cancellation reflects
zero and equality. Isomorphism of the transported map is equivalent to isomorphism of `f`.
No faithfulness or expected comparison isomorphism is assumed.
-/

noncomputable section

namespace CategoryTheory

open Limits

universe uC vC

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {U X Y V : C} (eK : U ≅ X) (eC : Y ≅ V)

/-- Actual isomorphic chart transport reflects equality of the original morphisms. -/
theorem isomorphicChart_eq_iff (f g : X ⟶ Y) :
    eK.hom ≫ f ≫ eC.hom = eK.hom ≫ g ≫ eC.hom ↔ f = g := by
  rw [cancel_epi, cancel_mono]

/-- Actual isomorphic chart transport reflects zero of the original morphism. -/
theorem isomorphicChart_eq_zero_iff (f : X ⟶ Y) :
    eK.hom ≫ f ≫ eC.hom = 0 ↔ f = 0 := by
  have hz : eK.hom ≫ (0 : X ⟶ Y) ≫ eC.hom = 0 := by simp
  rw [← hz, isomorphicChart_eq_iff]

/-- The original and actually transported morphisms are isomorphisms simultaneously. -/
theorem isomorphicChart_isIso_iff (f : X ⟶ Y) :
    IsIso (eK.hom ≫ f ≫ eC.hom) ↔ IsIso f := by
  constructor
  · intro h
    letI := h
    haveI : IsIso (f ≫ eC.hom) := IsIso.of_isIso_comp_left eK.hom (f ≫ eC.hom)
    exact IsIso.of_isIso_comp_right f eC.hom
  · intro h
    letI := h
    infer_instance

/-- Actual chart isomorphisms reflect monomorphism of the original morphism:
\(e_C\circ f\circ e_K\) is monic exactly when \(f\) is monic.
Source: the native mono-composition criteria for isomorphisms. -/
theorem isomorphicChart_mono_iff (f : X ⟶ Y) :
    Mono (eK.hom ≫ f ≫ eC.hom) ↔ Mono f := by
  simp

/-- Actual chart isomorphisms reflect epimorphism of the original morphism:
\(e_C\circ f\circ e_K\) is epic exactly when \(f\) is epic.
Source: the native epi-composition criteria for isomorphisms. -/
theorem isomorphicChart_epi_iff (f : X ⟶ Y) :
    Epi (eK.hom ≫ f ≫ eC.hom) ↔ Epi f := by
  simp

end CategoryTheory
