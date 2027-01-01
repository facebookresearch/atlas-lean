/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Logic.Equiv.Set
public import MathlibExt.CategoryTheory.Waldhausen.Basic

/-!
# Waldhausen structure on finite pointed sets without the gluing axiom

The pushout of a pointed injection `i : A ⟶ B` along `f : A ⟶ C` adds to `C`
exactly the elements of `B` outside the image of `i`. In particular this
construction does not require `f` to be injective.
-/

@[expose] public section

open CategoryTheory Limits ZeroObject

universe u

/-- The full subcategory of pointed types on the finite carriers. -/
abbrev FinitePointed :=
  ObjectProperty.FullSubcategory (fun X : Pointed.{u} => Finite X)

namespace FinitePointed

instance instFiniteCarrier (X : FinitePointed) : Finite X.obj := X.property

/-- A finite type equipped with a specified basepoint. -/
abbrev of {T : Type u} [Finite T] (t : T) : FinitePointed.{u} := ⟨Pointed.of t, inferInstance⟩

/-- The underlying function of a pointed map. -/
abbrev map {X Y : FinitePointed} (f : X ⟶ Y) : X.obj → Y.obj := f.hom.toFun

/-- Construct a map of finite pointed sets from a basepoint-preserving function. -/
def homMk {X Y : FinitePointed} (f : X.obj → Y.obj) (hf : f X.obj.point = Y.obj.point) : X ⟶ Y :=
  ObjectProperty.homMk ⟨f, hf⟩

/-- Pointed maps are determined by their action on elements. -/
lemma hom_ext {X Y : FinitePointed} {f g : X ⟶ Y} (h : ∀ x, map f x = map g x) : f = g :=
  ObjectProperty.hom_ext _ (Pointed.Hom.ext (funext h))

/-- The singleton finite pointed set. -/
abbrev singleton : FinitePointed.{u} := of (PUnit.unit : PUnit.{u + 1})

/-- The singleton is both initial and terminal among finite pointed sets. -/
lemma isZero_singleton : IsZero (singleton : FinitePointed.{u}) where
  unique_to Y := ⟨{
    default := homMk (fun _ => Y.obj.point) rfl
    uniq := fun f => hom_ext fun x => by cases x; exact f.hom.map_point }⟩
  unique_from _ := ⟨{
    default := homMk (fun _ => PUnit.unit) rfl
    uniq := fun _ => hom_ext fun _ => Subsingleton.elim _ _ }⟩

instance instHasZeroObject : HasZeroObject FinitePointed.{u} := isZero_singleton.hasZeroObject

variable {A B C : FinitePointed.{u}}

/-- The complement of the image of a pointed map on its target carrier. -/
abbrev Outside (i : A ⟶ B) := {b : B.obj // b ∉ Set.range (map i)}

/-- The pointed sum of `C` and the complement of the image of `i`, pointed in `C`. -/
abbrev pushoutObj (i : A ⟶ B) (C : FinitePointed.{u}) : FinitePointed.{u} :=
  of (Sum.inl C.obj.point : C.obj ⊕ Outside i)

/-- The leg from `C` of the complement-model pushout. -/
abbrev pushoutLeft (i : A ⟶ B) (C : FinitePointed.{u}) : C ⟶ pushoutObj i C := homMk Sum.inl rfl

open Classical in
/-- The leg from `B` uses `f` on the unique preimage of an element of the image of `i`,
and uses the complementary summand for all other elements. -/
noncomputable def pushoutRight (i : A ⟶ B) (hi : Function.Injective (map i)) (f : A ⟶ C) :
    B ⟶ pushoutObj i C :=
  homMk (fun b => if h : b ∈ Set.range (map i) then
    Sum.inl (map f ((Equiv.ofInjective (map i) hi).symm ⟨b, h⟩)) else Sum.inr ⟨b, h⟩) (by
      change (dite _ _ _ : C.obj ⊕ Outside i) = Sum.inl C.obj.point
      rw [← i.hom.map_point]
      simp [f.hom.map_point])

/-- The right leg on the image of `i` agrees with `f` followed by the left leg. -/
@[simp] lemma pushoutRight_image (i : A ⟶ B) (hi : Function.Injective (map i)) (f : A ⟶ C)
    (a : A.obj) : map (pushoutRight i hi f) (map i a) = Sum.inl (map f a) := by
  classical
  change dite _ _ _ = _
  rw [dite_eq_left (Set.mem_range_self a), Equiv.ofInjective_symm_apply]

/-- The right leg sends each element outside the image into the complement summand. -/
@[simp] lemma pushoutRight_outside (i : A ⟶ B) (hi : Function.Injective (map i)) (f : A ⟶ C)
    (b : Outside i) : map (pushoutRight i hi f) b.val = Sum.inr b := by
  classical
  change dite _ _ _ = _
  rw [dite_eq_right b.property]

/-- The leg from `C` in the complement model is injective. -/
lemma pushoutLeft_injective (i : A ⟶ B) (C : FinitePointed.{u}) :
    Function.Injective (map (pushoutLeft i C)) := Sum.inl_injective

/-- The two displayed legs give a pushout of `i` along the arbitrary pointed map `f`. -/
lemma isPushout_complement (i : A ⟶ B) (hi : Function.Injective (map i)) (f : A ⟶ C) :
    IsPushout f i (pushoutLeft i C) (pushoutRight i hi f) := by
  have w : f ≫ pushoutLeft i C = i ≫ pushoutRight i hi f :=
    hom_ext fun a => (pushoutRight_image i hi f a).symm
  refine IsPushout.of_isColimit' ⟨w⟩ (PushoutCocone.IsColimit.mk _ (fun s =>
    homMk (Sum.elim (map s.inl) (fun b => map s.inr b.val)) s.inl.hom.map_point) ?_ ?_ ?_)
  · intro s
    exact hom_ext fun _ => rfl
  · intro s
    apply hom_ext
    intro b
    change Sum.elim (map s.inl) (fun b : Outside i => map s.inr b.val)
      (map (pushoutRight i hi f) b) = map s.inr b
    by_cases hb : b ∈ Set.range (map i)
    · obtain ⟨a, rfl⟩ := hb
      rw [pushoutRight_image]
      exact congrFun (congrArg map s.condition) a
    · rw [pushoutRight_outside i hi f (⟨b, hb⟩ : Outside i)]
      rfl
  · intro s m hl hr
    apply hom_ext
    intro x
    cases x with
    | inl c => exact congrFun (congrArg map hl) c
    | inr b =>
      have hb := congrFun (congrArg map hr) b.val
      change map m (map (pushoutRight i hi f) b.val) = _ at hb
      rw [pushoutRight_outside] at hb
      exact hb

/-- The forgetful functor to the underlying finite carriers viewed as types. -/
def forgetToTypes : FinitePointed.{u} ⥤ Type u :=
  ObjectProperty.ι _ ⋙ CategoryTheory.forget Pointed.{u}

/-- Cofibrations are exactly maps injective on the underlying carriers. -/
def injections : MorphismProperty FinitePointed.{u} :=
  (MorphismProperty.monomorphisms (Type u)).inverseImage forgetToTypes

/-- Membership in the cofibration class can be tested on elements. -/
lemma injections_iff {X Y : FinitePointed} (f : X ⟶ Y) :
    injections f ↔ Function.Injective (map f) := CategoryTheory.mono_iff_injective _

/-- Finite pointed sets with injections and isomorphisms satisfy the Waldhausen axioms
without imposing a gluing axiom. -/
noncomputable instance instWaldhausen : WaldhausenCategoryWithoutGluing FinitePointed.{u} where
  cofibrations := injections
  weakEquivalences := MorphismProperty.isomorphisms _
  cofibrations_isMultiplicative := by unfold injections; infer_instance
  cofibrations_respectsIso := by unfold injections; infer_instance
  weakEquivalences_isMultiplicative := inferInstance
  weakEquivalences_respectsIso := inferInstance
  zero_isCofibration X f := by
    have e : (0 : FinitePointed.{u}) ≅ singleton :=
      (isZero_zero _).iso isZero_singleton
    have h : Function.Injective (map e.hom) :=
      CategoryTheory.mono_iff_injective _ |>.mp (inferInstance : Mono (forgetToTypes.map e.hom))
    exact (injections_iff f).2 fun x y _ => h (Subsingleton.elim _ _)
  cofibration_pushout i hi C f := by
    have h := (injections_iff i).1 hi
    exact ⟨pushoutObj i C, pushoutLeft i C, pushoutRight i h f,
      isPushout_complement i h f, (injections_iff _).2 (pushoutLeft_injective i C)⟩

end FinitePointed
