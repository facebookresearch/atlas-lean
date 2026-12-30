/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGCoherentIndexModels
public import MathlibExt.CategoryTheory.DGCoherentPosetIndex.Strings
public import Mathlib.Data.List.OfFn

/-!
# Encoding composable words by strings

A generator contributes a free letter for each internal vertex and a cut labeled by its
target. For fixed endpoints `a` and `b`, the full string of labeled letters and cuts uniquely
determines the word from `a` to `b`.
-/

@[expose] public section

namespace MathlibExt.CategoryTheory.DGCoherentPosetIndex

open DGCoherentIndexModels

variable {J : Type*} [PartialOrder J] {a b c : J} {m : ℕ}

/-- The ordered internal vertices of a generator. -/
def interior (g : Generator J a b m) : List J :=
  List.ofFn fun i : Fin m ↦ g.vertices i.castSucc.succ

/-- The letters of one generator, including its terminal cut. -/
def segment (g : Generator J a b m) : List (J ⊕ J) :=
  (interior g).map Sum.inl ++ [.inr b]

/-- Encode a word by reading its strict chains from source to target. -/
def encode : {a b : J} → Word J a b → List (J ⊕ J)
  | _, _, .nil _ => []
  | _, _, .cons g w => segment g ++ encode w

omit [PartialOrder J] in
private theorem segment_split {l l' : List J} {b b' : J} {s t : List (J ⊕ J)}
    (h : l.map Sum.inl ++ .inr b :: s = l'.map Sum.inl ++ .inr b' :: t) :
    l = l' ∧ b = b' ∧ s = t := by
  induction l generalizing l' with
  | nil => cases l' <;> simp_all
  | cons a l ih =>
    cases l' with
    | nil => simp at h
    | cons a' l' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Sum.inl.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := ih h.2
      simp [h.1]

private theorem interior_injective : Function.Injective (@interior J _ a b m) := by
  intro g g' h
  have hi := List.ofFn_injective h
  have he : g.vertices = g'.vertices := by
    funext j
    refine Fin.cases (g.first.trans g'.first.symm) (fun i ↦ ?_) j
    refine Fin.lastCases (g.last.trans g'.last.symm) (fun t ↦ ?_) i
    exact congrFun hi t
  cases g
  cases g'
  congr

/-- With source `a` and target `b` fixed, equality of the full labeled strings implies
that the composable words are equal. -/
theorem encode_injective : Function.Injective (@encode J _ a b) := by
  intro w
  induction w with
  | nil a =>
    intro w h
    cases w with
    | nil => rfl
    | cons g t => simp [encode, segment, List.append_assoc] at h
  | @cons a b c m g w ih =>
    intro w' h
    cases w' with
    | nil => simp [encode, segment, List.append_assoc] at h
    | @cons _ b' _ n g' t =>
      simp only [encode, segment, List.append_assoc, List.singleton_append] at h
      obtain ⟨hl, rfl, ht⟩ := segment_split h
      have hmn : m = n := by simpa [interior] using congrArg List.length hl
      subst n
      cases interior_injective hl
      cases ih ht
      rfl

/-- Concatenation on the composable word basis. -/
def concatenate : {a b : J} → Word J a b → Word J b c → Word J a c
  | _, _, .nil _, y => y
  | _, _, .cons g w, y => .cons g (concatenate w y)

/-- Encoding word composition concatenates the two strings. -/
@[simp] theorem encode_concatenate (w : Word J a b) (y : Word J b c) :
    encode (concatenate w y) = encode w ++ encode y := by
  induction w with
  | nil => rfl
  | cons g w ih => simp [concatenate, encode, ih, List.append_assoc]

/-- Degrees add when composable words are concatenated. -/
@[simp] theorem degree_concatenate (w : Word J a b) (y : Word J b c) :
    (concatenate w y).degree = w.degree + y.degree := by
  induction w with
  | nil => simp [concatenate, Word.degree]
  | cons g w ih => simp [concatenate, Word.degree, ih, add_assoc]

/-- The number of free letters reads off the grading of a word. -/
theorem degree_eq_neg_countP (w : Word J a b) :
    w.degree = -((encode w).countP Sum.isLeft : ℤ) := by
  induction w with
  | nil => rfl
  | cons g w ih => simp [encode, segment, interior, Function.comp_def, Word.degree, ih, add_comm]

end MathlibExt.CategoryTheory.DGCoherentPosetIndex
