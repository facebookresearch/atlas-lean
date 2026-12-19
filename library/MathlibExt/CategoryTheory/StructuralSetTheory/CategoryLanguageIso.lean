/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.StructuralSetTheory.CategoryLanguage

/-!
# Isomorphism invariance of the language of categories

An isomorphism of context assignments consists of an isomorphism at every object variable
and a commuting square at every arrow variable. Interpretation of terms respects these
squares. Consequently, satisfaction of formulas is invariant under context isomorphisms,
including quantifiers over objects and arrows with dependent endpoints.

## References

* [M. Shulman, *Comparing material and structural set theories*
  (§3, Lemma 3.4)][shulman2018materialStructural]
-/

@[expose] public section

namespace CategoryTheory.StructuralSetTheory.CategoryLanguage

universe v u

variable {C : Type u} [Category.{v} C] {Γ : Context}

/-- Compatible object isomorphisms between two assignments of the same context. -/
structure AssignmentIso (a b : Assignment Γ C) where
  /-- Isomorphism at each object variable. -/
  objIso (X : Fin Γ.objectCount) : a.obj X ≅ b.obj X
  /-- Every assigned arrow gives a commuting square. -/
  comm (i : Fin Γ.arrowCount) :
    a.hom i ≫ (objIso (Γ.target i)).hom = (objIso (Γ.source i)).hom ≫ b.hom i

namespace AssignmentIso

variable {a b c d : Assignment Γ C}

/-- Compatible context isomorphisms are determined by their object isomorphisms. -/
@[ext] theorem ext {e f : AssignmentIso a b}
    (h : ∀ X, e.objIso X = f.objIso X) : e = f := by
  cases e with
  | mk eObj eComm =>
    cases f with
    | mk fObj fComm =>
      have he : eObj = fObj := funext h
      cases he
      rfl

/-- The identity compatible isomorphism of a context assignment. -/
def refl (a : Assignment Γ C) : AssignmentIso a a where
  objIso X := Iso.refl (a.obj X)
  comm i := by simp

/-- Reverse every object isomorphism and its compatibility square. -/
def symm (e : AssignmentIso a b) : AssignmentIso b a where
  objIso X := (e.objIso X).symm
  comm i := by
    apply (cancel_epi (e.objIso (Γ.source i)).hom).mp
    rw [← Category.assoc, ← e.comm i]
    simp [Category.assoc]

/-- Compose compatible context isomorphisms object by object. -/
def trans (e : AssignmentIso a b) (f : AssignmentIso b c) : AssignmentIso a c where
  objIso X := e.objIso X ≪≫ f.objIso X
  comm i := by
    change a.hom i ≫ ((e.objIso (Γ.target i)).hom ≫ (f.objIso (Γ.target i)).hom) =
      ((e.objIso (Γ.source i)).hom ≫ (f.objIso (Γ.source i)).hom) ≫ c.hom i
    rw [← Category.assoc, e.comm i, Category.assoc, f.comm i, ← Category.assoc]

@[simp] theorem refl_trans (e : AssignmentIso a b) : (refl a).trans e = e := by
  apply ext
  intro X
  apply Iso.ext
  simp [trans, refl]

@[simp] theorem trans_refl (e : AssignmentIso a b) : e.trans (refl b) = e := by
  apply ext
  intro X
  apply Iso.ext
  simp [trans, refl]

@[simp] theorem trans_symm (e : AssignmentIso a b) : e.trans e.symm = refl a := by
  apply ext
  intro X
  apply Iso.ext
  simp [trans, symm, refl]

@[simp] theorem symm_trans (e : AssignmentIso a b) : e.symm.trans e = refl b := by
  apply ext
  intro X
  apply Iso.ext
  simp [trans, symm, refl]

/-- Composition of compatible context isomorphisms is associative. -/
theorem trans_assoc (e : AssignmentIso a b) (f : AssignmentIso b c)
    (g : AssignmentIso c d) : (e.trans f).trans g = e.trans (f.trans g) := by
  apply ext
  intro X
  apply Iso.ext
  simp [trans]

variable (e : AssignmentIso a b)

/-- Extend a context isomorphism by an isomorphism of the newly bound objects. -/
def withObj {X Y : C} (i : X ≅ Y) : AssignmentIso (a.withObj X) (b.withObj Y) where
  objIso j := Fin.cases (motive := fun j : Fin (Γ.objectCount + 1) =>
    (a.withObj X).obj j ≅ (b.withObj Y).obj j) i e.objIso j
  comm j := e.comm j

/-- Extend a context isomorphism by a compatible pair of newly bound arrows. -/
def withArrow (X Y : Fin Γ.objectCount) (f : a.obj X ⟶ a.obj Y) (g : b.obj X ⟶ b.obj Y)
    (h : f ≫ (e.objIso Y).hom = (e.objIso X).hom ≫ g) :
    AssignmentIso (a.withArrow X Y f) (b.withArrow X Y g) where
  objIso := e.objIso
  comm j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · exact h
    · exact e.comm k

/-- Interpretation of any arrow term commutes with the context isomorphism. -/
theorem realize_comm {X Y : Fin Γ.objectCount} (f : ArrowTerm Γ X Y) :
    f.realize a ≫ (e.objIso Y).hom = (e.objIso X).hom ≫ f.realize b := by
  induction f with
  | var i => exact e.comm i
  | id X => simp [ArrowTerm.realize]
  | comp f g ihf ihg =>
      simp only [ArrowTerm.realize, Category.assoc]
      rw [ihg, ← Category.assoc, ihf, Category.assoc]

/-- Equality of parallel terms is preserved and reflected by a context isomorphism. -/
theorem realize_equal_iff (e : AssignmentIso a b) {X Y : Fin Γ.objectCount}
    (f g : ArrowTerm Γ X Y) :
    f.realize a = g.realize a ↔ f.realize b = g.realize b := by
  constructor
  · intro h
    apply (cancel_epi (e.objIso X).hom).mp
    rw [← e.realize_comm f, ← e.realize_comm g, h]
  · intro h
    apply (cancel_mono (e.objIso Y).hom).mp
    rw [e.realize_comm f, e.realize_comm g, h]

end AssignmentIso

/-- Satisfaction is invariant under compatible isomorphisms of context assignments.

Source: [M. Shulman, *Comparing material and structural set theories*
(§3, Lemma 3.4)][shulman2018materialStructural]. -/
theorem Formula.realize_iff_of_iso {Γ : Context} (φ : Formula Γ) :
    ∀ {a b : Assignment Γ C}, AssignmentIso a b → (φ.Realize a ↔ φ.Realize b) := by
  induction φ with
  | falsum => intro a b e; rfl
  | equal f g => intro a b e; exact e.realize_equal_iff f g
  | imp φ ψ ihφ ihψ =>
      intro a b e
      exact imp_congr (ihφ e) (ihψ e)
  | allObj φ ih =>
      intro a b e
      exact forall_congr' fun X => ih (e.withObj (Iso.refl X))
  | allArrow X Y φ ih =>
      intro a b e
      constructor
      · intro h g
        let f : a.obj X ⟶ a.obj Y := (e.objIso X).hom ≫ g ≫ (e.objIso Y).inv
        have hf : f ≫ (e.objIso Y).hom = (e.objIso X).hom ≫ g := by
          simp [f, Category.assoc]
        exact (ih (e.withArrow X Y f g hf)).mp (h f)
      · intro h f
        let g : b.obj X ⟶ b.obj Y := (e.objIso X).inv ≫ f ≫ (e.objIso Y).hom
        have hg : f ≫ (e.objIso Y).hom = (e.objIso X).hom ≫ g := by
          simp [g]
        exact (ih (e.withArrow X Y f g hg)).mpr (h g)

end CategoryTheory.StructuralSetTheory.CategoryLanguage
