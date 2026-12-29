/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.StructuralSetTheory.CategoryLanguageIso
public import Mathlib.CategoryTheory.EssentialImage

/-!
# Equivalence invariance of the language of categories

A fully faithful, essentially surjective functor preserves and reflects satisfaction of
dependent category formulas. For object quantifiers, essential surjectivity supplies an
object isomorphism, and context-isomorphism invariance transports the bound assignment.
For arrow quantifiers, fullness supplies a preimage with the fixed endpoints.

## References

* [M. Shulman, *Comparing material and structural set theories*
  (§3, Lemma 3.5)][shulman2018materialStructural]
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.StructuralSetTheory.CategoryLanguage

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {Γ : Context}

namespace Assignment

/-- Apply a functor to every object and arrow of a context assignment. -/
def map (a : Assignment Γ C) (F : C ⥤ D) : Assignment Γ D where
  obj := F.obj ∘ a.obj
  hom i := F.map (a.hom i)

/-- Compare a mapped object extension with an extension by an isomorphic target object. -/
def mapWithObjIso (a : Assignment Γ C) (F : C ⥤ D) {X : C} {Y : D} (e : F.obj X ≅ Y) :
    AssignmentIso ((a.withObj X).map F) ((a.map F).withObj Y) where
  objIso j := Fin.cases (motive := fun j : Fin (Γ.objectCount + 1) =>
    ((a.withObj X).map F).obj j ≅ ((a.map F).withObj Y).obj j)
    e (fun j => Iso.refl (F.obj (a.obj j))) j
  comm j := by
    change F.map (a.hom j) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (a.hom j)
    simp

/-- Compare a mapped arrow extension with an extension by its image. -/
def mapWithArrowIso (a : Assignment Γ C) (F : C ⥤ D) (X Y : Fin Γ.objectCount)
    (f : a.obj X ⟶ a.obj Y) (g : F.obj (a.obj X) ⟶ F.obj (a.obj Y)) (h : F.map f = g) :
    AssignmentIso ((a.withArrow X Y f).map F) ((a.map F).withArrow X Y g) where
  objIso _ := Iso.refl _
  comm j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · change F.map f ≫ 𝟙 _ = 𝟙 _ ≫ g
      simpa using h
    · change F.map (a.hom k) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (a.hom k)
      simp

end Assignment

/-- Arrow-term interpretation commutes with applying a functor. -/
theorem ArrowTerm.realize_map {X Y : Fin Γ.objectCount} (f : ArrowTerm Γ X Y)
    (a : Assignment Γ C) (F : C ⥤ D) : f.realize (a.map F) = F.map (f.realize a) := by
  induction f with
  | var i => rfl
  | id X => simp [ArrowTerm.realize, Assignment.map]
  | comp f g ihf ihg =>
      change f.realize (a.map F) ≫ g.realize (a.map F) = F.map (f.realize a ≫ g.realize a)
      rw [ihf, ihg, F.map_comp]; rfl

/-- Fully faithful, essentially surjective functors preserve and reflect all category formulas.

Source: [M. Shulman, *Comparing material and structural set theories*
(§3, Lemma 3.5)][shulman2018materialStructural]. -/
theorem Formula.realize_iff_map (F : C ⥤ D) [F.Full] [F.Faithful] [F.EssSurj]
    {Γ : Context} (φ : Formula Γ) :
    ∀ a : Assignment Γ C, φ.Realize a ↔ φ.Realize (a.map F) := by
  induction φ with
  | falsum => intro a; rfl
  | equal f g =>
      intro a
      change f.realize a = g.realize a ↔ f.realize (a.map F) = g.realize (a.map F)
      rw [f.realize_map, g.realize_map]
      exact ⟨congrArg F.map, fun h => F.map_injective h⟩
  | imp φ ψ ihφ ihψ =>
      intro a
      exact imp_congr (ihφ a) (ihψ a)
  | allObj φ ih =>
      intro a
      constructor
      · intro h Y
        let X := F.objPreimage Y
        have hX := (ih (a.withObj X)).mp (h X)
        exact (φ.realize_iff_of_iso (a.mapWithObjIso F (F.objObjPreimageIso Y))).mp hX
      · intro h X
        have hX := (φ.realize_iff_of_iso (a.mapWithObjIso F (Iso.refl (F.obj X)))).mpr
          (h (F.obj X))
        exact (ih (a.withObj X)).mpr hX
  | allArrow X Y φ ih =>
      intro a
      constructor
      · intro h g
        let f : a.obj X ⟶ a.obj Y := F.preimage g
        have hf : F.map f = g := F.map_preimage g
        have hφ := (ih (a.withArrow X Y f)).mp (h f)
        exact (φ.realize_iff_of_iso (a.mapWithArrowIso F X Y f g hf)).mp hφ
      · intro h f
        have hφ := (φ.realize_iff_of_iso
          (a.mapWithArrowIso F X Y f (F.map f) rfl)).mpr (h (F.map f))
        exact (ih (a.withArrow X Y f)).mpr hφ

end CategoryTheory.StructuralSetTheory.CategoryLanguage
