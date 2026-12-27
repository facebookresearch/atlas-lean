/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-! # Unique word recovery from selected two-letter views -/

@[expose] public section
namespace LetterViews

/-- **A pair projection keeps just the letters equal to either of two selected symbols.**
It retains their original order and discards all other positions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, pp. 6–7; Exercise 25, shuffles, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
subsequences by deletion. Defined here. -/
def view {A : Type*} [DecidableEq A] (a b : A) (s : List A) :=
  s.filter (fun c => decide (c=a ∨ c=b))

/-- **An observation menu covers a word when it sees each unequal adjacent letter pair.**
The intended menus are symmetric; a pair need only be observed once even if it occurs
repeatedly. A word of length zero or one has no such requirement.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, pp. 6–7; Exercise 25, shuffles, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text treats
finite words and symbol order. Defined here. -/
def Covered {A : Type*} (R : A → A → Prop) : List A → Prop
  | a::b::s => (a≠b → R a b) ∧ Covered R (b::s) | _ => True

/-- **The views recover a word of known letter counts exactly when they cover its adjacency.**
Among all words with the same multiplicity of each symbol, the given word is uniquely
determined by the selected two-letter views if and only if the symmetric menu contains
every unequal adjacent pair of that word. No observation of a symbol against itself is
needed. This is uniqueness of one specified word, not of every word on the alphabet.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, pp. 6–7; Exercise 25, shuffles, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
subsequences and order-preserving shuffles. Proved here. -/
theorem recovery {A : Type*} [DecidableEq A] (R : A → A → Prop) (sym : ∀ a b, R a b → R b a)
    (s : List A) : (∀ t,s.Perm t → (∀ a b,R a b → view a b s=view a b t) → s=t) ↔ Covered R s := by
  have tail (a : A) (x : List A) (h : Covered R (a::x)) : Covered R x := by
    cases x <;> simp_all [Covered]
  have first (a b : A) (x : List A) (ne : a≠b) (m : b ∈ a::x) (h : Covered R (a::x)) :
      ∃ c,c≠b ∧ R c b ∧ (view c b (a::x)).head?=some c := by
    induction x generalizing a with
    | nil => simp_all
    | cons z x ih =>
      by_cases e : z=b
      · subst z; exact ⟨a,ne,h.1 ne,by simp [view]⟩
      · obtain ⟨c,cb,rc,head⟩ := ih z e (by simpa [Ne.symm ne] using m) (tail _ _ h)
        refine ⟨c,cb,rc,?_⟩; by_cases ea : a=c
        · subst c; simp [view]
        · simpa [view,ea,ne] using head
  induction s with
  | nil => simp [Covered]
  | cons a s ih =>
    constructor
    · intro unique
      have cov : Covered R s := ih.mp (by
        intro t perm eq; have e := unique (a::t) (perm.cons a) (by
          intro u v h; by_cases seen : a=u ∨ a=v <;> simp_all [view])
        exact List.cons.inj e |>.2)
      cases s with
      | nil => trivial
      | cons b s =>
        refine ⟨?_,cov⟩; intro ne; by_contra miss
        have eq := unique (b::a::s) (.swap ..) (by
          intro u v yes
          by_cases au : a=u <;> by_cases av : a=v <;> by_cases bu : b=u <;> by_cases bv : b=v <;>
            simp_all [view])
        exact ne (List.cons.inj eq).1
    · intro h t perm eq; cases t with
      | nil => simp at perm
      | cons b t =>
        have same : a=b := by
          by_contra ne; have m : b ∈ a::s := perm.mem_iff.mpr (by simp)
          obtain ⟨c,cb,r,hd⟩ := first a b s ne m h
          have opp := congrArg List.head? (eq c b r); rw [hd] at opp
          exact cb (by simpa [view] using opp)
        subst b; congr 1; apply ih.mpr (tail _ _ h) _ (List.Perm.cons_inv perm)
        intro u v yes; have e := eq u v yes; by_cases m : a=u ∨ a=v <;> simpa [view,m] using e

end LetterViews
