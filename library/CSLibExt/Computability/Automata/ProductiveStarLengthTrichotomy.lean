/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RegularExpressions
import Mathlib.Tactic

/-! # A finite maximum or an explicit pumping family for each expression -/

@[expose] public section
namespace RegexExtent

/-- **A length certificate records emptiness, an attained maximum, or a word that can be pumped.**
An unbounded certificate stores left context, repeated block and right context in order;
the soundness theorem ensures that its block is nonempty and any repetition count works.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
§§2.5–2.7 and Exercise 1(e), pp. 5–9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This packages
finite and productive cases in the source's expression semantics. -/
inductive Extent (A : Type*) where
  | dead | top (w : List A) | ray (l b r : List A)
  deriving Repr, DecidableEq

private def alt {A} : Extent A → Extent A → Extent A
  | .dead,y => y | x,.dead => x | .ray l b r,_ => .ray l b r | _,.ray l b r => .ray l b r
  | .top x,.top y => .top (if x.length≤y.length then y else x)

private def join {A} : Extent A → Extent A → Extent A
  | .dead,_ | _,.dead => .dead | .top x,.top y => .top (x++y)
  | .top x,.ray l b r => .ray (x++l) b r | .ray l b r,.top y => .ray l b (r++y)
  | .ray l b r,.ray i _ k => .ray l b (r++i++k)

private def close {A} : Extent A → Extent A
  | .dead | .top [] => .top [] | .top (a::w) => .ray [] (a::w) []
  | .ray l b r => .ray [] (l++b++r) []

/-- **Propagate a checkable length certificate through all regular-expression operations.**
Union keeps a ray if either side has one. Otherwise it takes a longest available match, the
right one on equal lengths, or returns `dead` if both sides are empty. Concatenation first
checks for an empty side. For a star, one nonempty body word suffices to give the pump;
a body containing no nonempty word instead yields just the empty word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
§§2.5–2.7 and Exercise 1(e), pp. 5–9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text
characterizes finite stars. This classifier also carries witnesses through surrounding dead,
alternative and concatenated subexpressions. -/
@[no_expose] def classify {A : Type*} : RegularExpression A → Extent A
  | .zero => .dead | .epsilon => .top [] | .char a => .top [a]
  | .plus l r => alt (classify l) (classify r) | .comp l r => join (classify l) (classify r)
  | .star r => close (classify r)

private def valid {A : Type*} (L : Language A) : Extent A → Prop
  | .dead => ∀ w, w ∉ L | .top w => w ∈ L ∧ ∀ u ∈ L, u.length≤w.length
  | .ray l b r => b≠[] ∧ ∀ n : Nat, l++(List.replicate n b).flatten++r ∈ L

private theorem catOK {A} (L K : Language A) (x y : Extent A) (hx : valid L x) (hy : valid K y) :
    valid (L*K) (join x y) := by
  have glue (p q : List A) (hp : p ∈ L) (hq : q ∈ K) : p++q ∈ L*K :=
    Language.mem_mul.mpr ⟨p,hp,q,hq,rfl⟩
  cases x with
  | dead => cases y <;> simp_all [valid,join,Language.mem_mul]
  | top p => cases y with
    | dead => simp_all [valid,join,Language.mem_mul]
    | top q => refine ⟨glue _ _ hx.1 hy.1,?_⟩; intro w hw
               obtain ⟨a,ha,b,hb,rfl⟩ := Language.mem_mul.mp hw
               simpa using Nat.add_le_add (hx.2 _ ha) (hy.2 _ hb)
    | ray l b r => refine ⟨hy.1,fun n => ?_⟩
                   simpa [List.append_assoc] using glue _ _ hx.1 (hy.2 n)
  | ray l b r => cases y with
    | dead => simp_all [valid,join,Language.mem_mul]
    | top q => refine ⟨hx.1,fun n => ?_⟩; simpa [List.append_assoc] using glue _ _ (hx.2 n) hy.1
    | ray i j k =>
      have base : i++k ∈ K := by simpa using hy.2 0
      refine ⟨hx.1,fun n => ?_⟩; simpa [List.append_assoc] using glue _ _ (hx.2 n) base

/-- **Each classifier result certifies its advertised length behavior in the native language.**
The `dead` case means that no word matches. The bounded case provides a matching word at least
as long as every match, so the maximum length is attained. In the ray
case a nonempty repeated block can be inserted any number of times between the two
recorded contexts; its length therefore grows without bound. The empty alphabet and
expressions accepting only the empty word require no separate assumptions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
§§2.5–2.7 and Exercise 1(e), pp. 5–9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This certificate
trichotomy is derived by structural induction from the book's language operations and its
finite-star criterion. -/
theorem sound {A : Type*} (r : RegularExpression A) : match classify r with
    | .dead => ∀ w, w ∉ r.matches'
    | .top w => w ∈ r.matches' ∧ ∀ v ∈ r.matches', v.length≤w.length
    | .ray l b s => b≠[] ∧ ∀ n : Nat, l++(List.replicate n b).flatten++s ∈ r.matches' := by
  change valid r.matches' (classify r)
  induction r with
  | zero => simp [classify,valid]
  | epsilon => simp [classify,valid]
  | char a => change [a] ∈ ({[a]}:Set _) ∧ _; exact ⟨rfl,fun _ h => by cases h; rfl⟩
  | plus l r il ir =>
    cases x : classify l <;> cases y : classify r <;> simp [x,y,valid] at il ir <;>
      simp only [classify,x,y,alt,valid,RegularExpression.matches',Language.mem_add] <;>
        (try split) <;> grind
  | comp l r il ir => exact catOK _ _ _ _ il ir
  | star r ih =>
    have empty (h : ∀ u ∈ r.matches', u=([]:List A)) : ∀ w ∈ r.star.matches', w=[] := by
      intro w hw; obtain ⟨ws,rfl,all⟩ := Language.mem_kstar.mp hw
      simpa using List.flatten_eq_nil_iff.mpr (fun u hu => h _ (all _ hu))
    have loop (w : List A) (hw : w ∈ r.matches') (n : Nat) :
        (List.replicate n w).flatten ∈ r.star.matches' := Language.join_mem_kstar
          (by intro u hu; have := List.eq_of_mem_replicate hu; simpa [this] using hw)
    cases x : classify r with
    | dead =>
      simp only [classify,x,close,valid]; refine ⟨Language.nil_mem_kstar _,?_⟩; intro v hv
      have z := empty (fun u hu => False.elim (by rw [x] at ih; exact ih u hu)) v hv
      simp [z]
    | top w => cases w with
      | nil =>
        rw [x] at ih; simp only [classify,x,close,valid]; refine ⟨Language.nil_mem_kstar _,?_⟩
        intro v hv; rw [empty (fun u hu =>
          List.length_eq_zero_iff.mp (Nat.le_zero.mp (ih.2 u hu))) v hv]
      | cons a w =>
        rw [x] at ih; simp only [classify,x,close,valid,List.nil_append,List.append_nil]
        exact ⟨by simp,loop _ ih.1⟩
    | ray l b s =>
      rw [x] at ih; obtain ⟨ne,pump⟩ := ih
      have base : l++b++s ∈ r.matches' := by simpa using pump 1
      simp only [classify,x,close,valid,List.nil_append,List.append_nil]
      exact ⟨by simp [ne],loop _ base⟩

end RegexExtent
