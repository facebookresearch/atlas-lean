/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.StructuralSetTheory.CategoryLanguageIso

/-!
# Substitution in the dependent language of categories

A substitution renames object variables and replaces each arrow variable by a parallel
arrow term. Under an object or arrow quantifier, old terms are weakened and the newly bound
variable remains fresh. The interpretation of a substituted formula is its interpretation
under the induced context assignment.

These operations are derived for the language described in the reference below.

## References

* [M. Shulman, *Comparing material and structural set theories*
  (§3, Definition 3.1, Notation 3.2 and Definition 3.3)][shulman2018materialStructural]
-/

@[expose] public section

namespace CategoryTheory.StructuralSetTheory.CategoryLanguage

universe v u

/-- Regard an arrow term in a context extended by a fresh object. -/
def ArrowTerm.weakenObj {Γ : Context} : {X Y : Fin Γ.objectCount} → ArrowTerm Γ X Y →
    ArrowTerm Γ.withObj X.succ Y.succ
  | _, _, .var i => ArrowTerm.var (Γ := Γ.withObj) i
  | _, _, .id X => ArrowTerm.id (Γ := Γ.withObj) X.succ
  | _, _, .comp f g => ArrowTerm.comp (Γ := Γ.withObj) f.weakenObj g.weakenObj

/-- Regard an arrow term in a context extended by a fresh arrow. -/
def ArrowTerm.weakenArrow {Γ : Context} (A B : Fin Γ.objectCount) :
    {X Y : Fin Γ.objectCount} → ArrowTerm Γ X Y → ArrowTerm (Γ.withArrow A B) X Y
  | _, _, .var i => ArrowTerm.var (Γ := Γ.withArrow A B) i.succ
  | _, _, .id X => ArrowTerm.id (Γ := Γ.withArrow A B) X
  | _, _, .comp f g => ArrowTerm.comp (Γ := Γ.withArrow A B)
      (f.weakenArrow A B) (g.weakenArrow A B)

/-- A substitution of object variables and well-typed arrow terms between finite contexts. -/
structure Substitution (Γ Δ : Context) where
  /-- Target object variable for each source object variable. -/
  obj : Fin Γ.objectCount → Fin Δ.objectCount
  /-- Target arrow term for each source arrow variable, with the renamed endpoints. -/
  hom (i : Fin Γ.arrowCount) : ArrowTerm Δ (obj (Γ.source i)) (obj (Γ.target i))

/-- Substitute well-typed terms for the arrow variables of an arrow term. -/
def ArrowTerm.subst {Γ Δ : Context} : {X Y : Fin Γ.objectCount} → ArrowTerm Γ X Y →
    (s : Substitution Γ Δ) → ArrowTerm Δ (s.obj X) (s.obj Y)
  | _, _, .var i, s => s.hom i
  | _, _, .id X, s => .id (s.obj X)
  | _, _, .comp f g, s => .comp (f.subst s) (g.subst s)

namespace Substitution

/-- The substitution that retains every variable. -/
def refl (Γ : Context) : Substitution Γ Γ where
  obj := id
  hom := ArrowTerm.var

/-- Compose substitutions by substituting in every assigned arrow term. -/
def trans {Γ Δ Θ : Context} (r : Substitution Γ Δ) (s : Substitution Δ Θ) :
    Substitution Γ Θ where
  obj := s.obj ∘ r.obj
  hom i := (r.hom i).subst s

/-- Extend a substitution under an object binder, retaining its fresh object variable. -/
def withObj {Γ Δ : Context} (s : Substitution Γ Δ) : Substitution Γ.withObj Δ.withObj where
  obj i := Fin.cases (motive := fun _ : Fin (Γ.objectCount + 1) =>
    Fin (Δ.objectCount + 1)) 0 (Fin.succ ∘ s.obj) i
  hom i := (s.hom i).weakenObj

/-- Extend a substitution under an arrow binder, retaining its fresh arrow variable. -/
def withArrow {Γ Δ : Context} (s : Substitution Γ Δ) (X Y : Fin Γ.objectCount) :
    Substitution (Γ.withArrow X Y) (Δ.withArrow (s.obj X) (s.obj Y)) where
  obj := s.obj
  hom i := Fin.cases (motive := fun i : Fin (Γ.arrowCount + 1) =>
    ArrowTerm (Δ.withArrow (s.obj X) (s.obj Y))
      (s.obj ((Γ.withArrow X Y).source i)) (s.obj ((Γ.withArrow X Y).target i)))
    (.var 0) (fun i => (s.hom i).weakenArrow (s.obj X) (s.obj Y)) i

end Substitution

/-- Capture-avoiding substitution in category formulas. -/
def Formula.subst : {Γ Δ : Context} → Formula Γ → Substitution Γ Δ → Formula Δ
  | _, _, .falsum, _ => .falsum
  | _, _, .equal f g, s => .equal (f.subst s) (g.subst s)
  | _, _, .imp φ ψ, s => .imp (φ.subst s) (ψ.subst s)
  | _, _, .allObj φ, s => .allObj (φ.subst s.withObj)
  | _, _, .allArrow X Y φ, s => .allArrow (s.obj X) (s.obj Y) (φ.subst (s.withArrow X Y))

variable {C : Type u} [Category.{v} C]

/-- Weakening under an object binder retains the interpretation of an old arrow term. -/
theorem ArrowTerm.realize_weakenObj {Γ : Context} {X Y : Fin Γ.objectCount}
    (f : ArrowTerm Γ X Y) (a : Assignment Γ C) (Z : C) :
    f.weakenObj.realize (a.withObj Z) = f.realize a := by
  induction f with
  | var i => simp [weakenObj, realize, Assignment.withObj]
  | id X => rfl
  | comp f g ihf ihg => simp [weakenObj, realize, ihf, ihg]; rfl

/-- Weakening under an arrow binder retains the interpretation of an old arrow term. -/
theorem ArrowTerm.realize_weakenArrow {Γ : Context} {X Y : Fin Γ.objectCount}
    (f : ArrowTerm Γ X Y) (a : Assignment Γ C) (A B : Fin Γ.objectCount)
    (g : a.obj A ⟶ a.obj B) :
    (f.weakenArrow A B).realize (a.withArrow A B g) = f.realize a := by
  induction f with
  | var i => simp [weakenArrow, realize, Assignment.withArrow, Context.withArrow]; rfl
  | id X => rfl
  | comp f g ihf ihg => simp [weakenArrow, realize, ihf, ihg]; rfl

namespace Assignment

/-- Interpret a substituted context by interpreting its assigned arrow terms. -/
def pullback {Γ Δ : Context} (a : Assignment Δ C) (s : Substitution Γ Δ) :
    Assignment Γ C where
  obj := a.obj ∘ s.obj
  hom i := (s.hom i).realize a

/-- Interpreted substitution commutes with a fresh object extension,
up to context isomorphism. -/
def pullbackWithObjIso {Γ Δ : Context} (a : Assignment Δ C) (s : Substitution Γ Δ) (X : C) :
    AssignmentIso ((a.withObj X).pullback s.withObj) ((a.pullback s).withObj X) where
  objIso j := Fin.cases (motive := fun j : Fin (Γ.objectCount + 1) =>
    ((a.withObj X).pullback s.withObj).obj j ≅ ((a.pullback s).withObj X).obj j)
    (Iso.refl X) (fun j => Iso.refl (a.obj (s.obj j))) j
  comm i := by
    change (s.hom i).weakenObj.realize (a.withObj X) ≫ 𝟙 _ = 𝟙 _ ≫ (s.hom i).realize a
    simpa only [Category.comp_id, Category.id_comp] using
      (s.hom i).realize_weakenObj a X

/-- Interpreted substitution commutes with extension by a fresh arrow, up to context isomorphism. -/
def pullbackWithArrowIso {Γ Δ : Context} (a : Assignment Δ C) (s : Substitution Γ Δ)
    (X Y : Fin Γ.objectCount) (f : a.obj (s.obj X) ⟶ a.obj (s.obj Y)) :
    AssignmentIso ((a.withArrow (s.obj X) (s.obj Y) f).pullback (s.withArrow X Y))
      ((a.pullback s).withArrow X Y f) where
  objIso _ := Iso.refl _
  comm i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change f ≫ 𝟙 _ = 𝟙 _ ≫ f
      simp
    · change ((s.hom j).weakenArrow (s.obj X) (s.obj Y)).realize
        (a.withArrow (s.obj X) (s.obj Y) f) ≫ 𝟙 _ = 𝟙 _ ≫ (s.hom j).realize a
      simpa only [Category.comp_id, Category.id_comp] using
        (s.hom j).realize_weakenArrow a (s.obj X) (s.obj Y) f

end Assignment

/-- Pull a compatible context isomorphism back along a typed substitution. -/
def AssignmentIso.pullback {Γ Δ : Context} {a b : Assignment Δ C}
    (e : AssignmentIso a b) (s : Substitution Γ Δ) :
    AssignmentIso (a.pullback s) (b.pullback s) where
  objIso X := e.objIso (s.obj X)
  comm i := e.realize_comm (s.hom i)

/-- Substitution retains identity context isomorphisms. -/
@[simp] theorem AssignmentIso.pullback_refl {Γ Δ : Context} (a : Assignment Δ C)
    (s : Substitution Γ Δ) : (AssignmentIso.refl a).pullback s =
      AssignmentIso.refl (a.pullback s) := by
  apply AssignmentIso.ext
  intro X
  rfl

/-- Substitution commutes with reversal of compatible context isomorphisms. -/
@[simp] theorem AssignmentIso.pullback_symm {Γ Δ : Context} {a b : Assignment Δ C}
    (e : AssignmentIso a b) (s : Substitution Γ Δ) :
    e.symm.pullback s = (e.pullback s).symm := by
  apply AssignmentIso.ext
  intro X
  rfl

/-- Substitution commutes with composition of compatible context isomorphisms. -/
@[simp] theorem AssignmentIso.pullback_trans {Γ Δ : Context} {a b c : Assignment Δ C}
    (e : AssignmentIso a b) (f : AssignmentIso b c) (s : Substitution Γ Δ) :
    (e.trans f).pullback s = (e.pullback s).trans (f.pullback s) := by
  apply AssignmentIso.ext
  intro X
  rfl

/-- Arrow-term substitution agrees with substitution in its assignment. -/
theorem ArrowTerm.realize_subst {Γ Δ : Context} {X Y : Fin Γ.objectCount}
    (f : ArrowTerm Γ X Y) (s : Substitution Γ Δ) (a : Assignment Δ C) :
    (f.subst s).realize a = f.realize (a.pullback s) := by
  induction f with
  | var i => rfl
  | id X => rfl
  | comp f g ihf ihg => simp [subst, realize, ihf, ihg]; rfl

/-- Identity substitution retains an arrow term as syntax. -/
@[simp] theorem ArrowTerm.subst_refl {Γ : Context} {X Y : Fin Γ.objectCount}
    (f : ArrowTerm Γ X Y) : f.subst (Substitution.refl Γ) = f := by
  induction f with
  | var i => rfl
  | id X => rfl
  | comp f g ihf ihg => simp [subst, ihf, ihg]; rfl

/-- Successive substitutions in an arrow term agree with the composed substitution. -/
theorem ArrowTerm.subst_trans {Γ Δ Θ : Context} {X Y : Fin Γ.objectCount}
    (f : ArrowTerm Γ X Y) (r : Substitution Γ Δ) (s : Substitution Δ Θ) :
    (f.subst r).subst s = f.subst (r.trans s) := by
  induction f with
  | var i => rfl
  | id X => rfl
  | comp f g ihf ihg => simp [subst, ihf, ihg]; rfl

/-- Formula substitution agrees with substitution in its assignment, including dependent binders. -/
theorem Formula.realize_subst {Γ : Context} (φ : Formula Γ) :
    ∀ {Δ : Context} (s : Substitution Γ Δ) (a : Assignment Δ C),
      (φ.subst s).Realize a ↔ φ.Realize (a.pullback s) := by
  induction φ with
  | falsum => intro Δ s a; rfl
  | equal f g =>
      intro Δ s a
      simp only [subst, Realize, ArrowTerm.realize_subst]; rfl
  | imp φ ψ ihφ ihψ =>
      intro Δ s a
      exact imp_congr (ihφ s a) (ihψ s a)
  | allObj φ ih =>
      intro Δ s a
      exact forall_congr' fun X => (ih s.withObj (a.withObj X)).trans
        (φ.realize_iff_of_iso (a.pullbackWithObjIso s X))
  | allArrow X Y φ ih =>
      intro Δ s a
      exact forall_congr' fun f => (ih (s.withArrow X Y)
        (a.withArrow (s.obj X) (s.obj Y) f)).trans
        (φ.realize_iff_of_iso (a.pullbackWithArrowIso s X Y f))

end CategoryTheory.StructuralSetTheory.CategoryLanguage
