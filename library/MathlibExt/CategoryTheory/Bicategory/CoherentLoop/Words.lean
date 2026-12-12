/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Monoidal.Free.Coherence

/-!
# Coherent evaluation of loop words in an arbitrary bicategory

The source is the free monoidal category of bracketed words. Its interpretation
uses the original bicategory associator and both original unitors. Concatenation
comparisons are constructed from those maps; their three compatibility equations
follow from the monoidal coherence theorem, with no word law supplied as an input.

This is a word representation for the local weak-functor part of a rotation
action. It does not identify signed words with integers or construct a monoidal
comparison with the fundamental two-groupoid of the circle.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.CoherentLoop

open CategoryTheory Category
open scoped MonoidalCategory

universe w v u l

namespace Word

variable {L : Type l}

/-- A fixed right bracketing retains the nullary word as the formal unit. -/
def bracket : List L → FreeMonoidalCategory L
  | [] => .unit
  | x :: xs => .tensor (.of x) (bracket xs)

/-- Concatenate through the actual formal left unitor and associators. -/
def merge : (xs ys : List L) →
    bracket xs ⊗ bracket ys ≅ bracket (xs ++ ys)
  | [], ys => MonoidalCategory.leftUnitor (bracket ys)
  | x :: xs, ys =>
    MonoidalCategory.associator (.of x) (bracket xs) (bracket ys) ≪≫
      MonoidalCategory.whiskerLeftIso (.of x) (merge xs ys)

/-- The entire three-word comparison agrees with the route through the associator. -/
theorem merge_associativity (xs ys zs : List L) :
    MonoidalCategory.whiskerRightIso (merge xs ys) (bracket zs) ≪≫
      merge (xs ++ ys) zs ≪≫
        eqToIso (congrArg bracket (List.append_assoc xs ys zs)) =
    MonoidalCategory.associator (bracket xs) (bracket ys) (bracket zs) ≪≫
      MonoidalCategory.whiskerLeftIso (bracket xs) (merge ys zs) ≪≫
        merge xs (ys ++ zs) := by
  apply Iso.ext
  exact Subsingleton.elim _ _

/-- The empty first word has the prescribed original left-unit comparison. -/
theorem merge_left_unit (xs : List L) :
    merge [] xs = MonoidalCategory.leftUnitor (bracket xs) := rfl

/-- The empty last word has the prescribed original right-unit comparison. -/
theorem merge_right_unit (xs : List L) :
    merge xs [] ≪≫ eqToIso (congrArg bracket (List.append_nil xs)) =
      MonoidalCategory.rightUnitor (bracket xs) := by
  apply Iso.ext
  exact Subsingleton.elim _ _

end Word

variable {B : Type u} [Bicategory.{w, v} B] {a : B} {L : Type l}

/-- Interpret every formal word in the original endomorphism monoidal category. -/
def wordFunctor (f : L → (a ⟶ a)) : FreeMonoidalCategory L ⥤ EndMonoidal a :=
  FreeMonoidalCategory.project f

instance (f : L → (a ⟶ a)) : (wordFunctor f).Monoidal :=
  inferInstanceAs (FreeMonoidalCategory.project f).Monoidal

/-- Evaluate a list using its fixed bracketing, including the actual identity tail. -/
def wordValue (f : L → (a ⟶ a)) (xs : List L) : a ⟶ a :=
  (wordFunctor f).obj (Word.bracket xs)

@[simp] theorem wordValue_nil (f : L → (a ⟶ a)) : wordValue f [] = 𝟙 a := rfl

@[simp] theorem wordValue_cons (f : L → (a ⟶ a)) (x : L) (xs : List L) :
    wordValue f (x :: xs) = f x ≫ wordValue f xs := rfl

/-- The whole original concatenation isomorphism is an image of the structural word map. -/
def wordComposition (f : L → (a ⟶ a)) (xs ys : List L) :
    wordValue f xs ≫ wordValue f ys ≅ wordValue f (xs ++ ys) :=
  (wordFunctor f).mapIso (Word.merge xs ys)

/-- The endpoint transport retains the list-associativity equality. -/
def wordAssociationTransport (f : L → (a ⟶ a)) (xs ys zs : List L) :
    wordValue f ((xs ++ ys) ++ zs) ≅ wordValue f (xs ++ (ys ++ zs)) :=
  (wordFunctor f).mapIso
    (eqToIso (congrArg Word.bracket (List.append_assoc xs ys zs)))

/-- The nullary right endpoint transport retains the actual append-nil equality. -/
def wordRightUnitTransport (f : L → (a ⟶ a)) (xs : List L) :
    wordValue f (xs ++ []) ≅ wordValue f xs :=
  (wordFunctor f).mapIso (eqToIso (congrArg Word.bracket (List.append_nil xs)))

end CategoryTheory.Bicategory.CoherentLoop
