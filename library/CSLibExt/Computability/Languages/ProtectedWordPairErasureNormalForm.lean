/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Adjacent-pair erasure with protected sites -/

@[expose] public section
namespace BarrierErase
variable {A B : Type*} [DecidableEq A]

/-- **Only ordinary letters with the same name may cancel.**
Protected labels on the right of the sum cannot participate, even when equal.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, contiguous factors and concatenation, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
word factors. This cancellation convention is local. Defined here. -/
def cancels : A ⊕ B → A ⊕ B → Bool
  | .inl a,.inl b => decide (a=b) | _,_ => false

/-- **Push a letter, or remove the top letter if the two cancel.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, contiguous factors and concatenation, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
contiguous factors. The stack update is local. Defined here. -/
def push (x : A ⊕ B) : List (A ⊕ B) → List (A ⊕ B)
  | [] => [x] | y::s => if cancels x y then s else x::y::s

/-- **The reduced stack scans a word from right to left.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, contiguous factors and concatenation, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
finite words. The reduction algorithm is local. Defined here. -/
def normal : List (A ⊕ B) → List (A ⊕ B)
  | [] => [] | x::s => push x (normal s)

/-- **A reduction deletes any number of equal ordinary pairs that are adjacent at deletion time.**
Deletion at the head, passage under a fixed first symbol, and composition generate
all such histories without assigning an order of preference to the pairs.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, contiguous factors and concatenation, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
contiguous factors. The reduction relation is local. Defined here. -/
inductive Red : List (A ⊕ B) → List (A ⊕ B) → Prop
  | refl (s) : Red s s
  | pair (a : A) (w) : Red (.inl a::.inl a::w) w
  | cons (x) {v w} : Red v w → Red (x::v) (x::w)
  | trans {u v w} : Red u v → Red v w → Red u w

/-- **Protected occurrences survive alone exactly when every gap around them reduces to empty.**
The stack is reachable and has no eligible pair. Every irreducible descendant is that
same stack. In the marked word, each listed ordinary gap ends at one protected label;
the final ordinary gap comes after the last label. This includes adjacent protected
sites, repeated protected labels and the completely unmarked case.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, contiguous factors and concatenation, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
word concatenation. The normal form and survivor test are local. Proved here. -/
theorem survivors (v : List (A ⊕ B)) (rows : List (List A × B)) (last : List A) :
    let plain := fun g : List A => g.map (Sum.inl : A → A ⊕ B)
    let word := fun rs : List (List A × B) =>
      rs.foldr (fun p s => plain p.1++Sum.inr p.2::s) (plain last)
    let marks := fun rs : List (List A × B) => rs.map (fun p => (Sum.inr p.2 : A ⊕ B))
    let clean := fun s : List (A ⊕ B) => s.IsChain (fun a b => cancels a b=false)
    (Red v (normal v) ∧ clean (normal v) ∧ ∀ s,Red v s → clean s → s=normal v) ∧
      (Red (word rows) (marks rows) ↔ normal (plain last)=[] ∧
        ∀ p ∈ rows,normal (plain p.1)=[]) := by
  intro plain word marks clean
  have okPush (x : A ⊕ B) (s) (h : clean s) : clean (push x s) := by
    cases s with
    | nil => exact List.isChain_singleton _
    | cons y s => by_cases eq : cancels x y=true
                  · rw [push,ite_eq_left eq]; exact h.tail
                  · simp only [push,ite_eq_right eq]
                    exact List.isChain_cons_cons.mpr ⟨by simpa using eq,h⟩
  have ok (s : List (A ⊕ B)) : clean (normal s) := by
    induction s with | nil => exact .nil | cons x s ih => exact okPush _ _ ih
  have invol (a : A) (s : List (A ⊕ B)) (h : clean s) : push (.inl a) (push (.inl a) s)=s := by
    cases s with
    | nil => simp [push,cancels]
    | cons y s => cases y with
      | inr b => simp [push,cancels]
      | inl b => by_cases eq : a=b
                 · subst b; cases s with
                   | nil => simp [push,cancels]
                   | cons y s => have e := h.rel
                                 cases y <;> simp_all [push,cancels]
                 · simp [push,cancels,eq]
  have invariant {u s : List (A ⊕ B)} (r : Red u s) : normal u=normal s := by
    induction r with
    | refl => rfl
    | pair a s => exact invol a _ (ok s)
    | cons x _ ih => exact congrArg (push x) ih
    | trans _ _ l r => exact l.trans r
  have unchanged (s : List (A ⊕ B)) (m : clean s) : normal s=s := by
    induction s with
    | nil => rfl
    | cons x s ih => rw [normal,ih m.tail]; cases s with
      | nil => rfl
      | cons y w => have h := m.rel; simp [push,h]
  have attain (s : List (A ⊕ B)) : Red s (normal s) := by
    induction s with
    | nil => exact .refl _
    | cons x s ih => apply Red.trans (Red.cons x ih); change Red (x::normal s) (push x (normal s))
                     cases normal s with
                     | nil => exact .refl _
                     | cons y w => by_cases m : cancels x y=true
                                   · rw [push,ite_eq_left m]
                                     cases x <;> cases y <;> simp only [cancels,decide_eq_true_eq,
                                       Bool.false_eq_true] at m
                                     rename_i a b; subst b; exact .pair _ _
                                   · rw [push,ite_eq_right m]; exact .refl _
  have gap (g : List A) (b : B) (s : List (A ⊕ B)) :
      normal (plain g++Sum.inr b::s)=normal (plain g)++Sum.inr b::normal s := by
    induction g with
    | nil => cases h : normal s <;> simp [plain,normal,push,cancels,h]
    | cons a g ih => change push (.inl a) (normal (plain g++Sum.inr b::s))=_; rw [ih]
                     change _=push (.inl a) (normal (plain g))++_; cases normal (plain g) with
                     | nil => rfl
                     | cons y w => by_cases h : cancels (Sum.inl a) y <;> simp [push,h]
  have markerClean (rs : List (List A × B)) : clean (marks rs) := by
    induction rs with
    | nil => exact .nil
    | cons p r ih => cases r <;> simp_all [clean,marks,cancels]
  have lower (rs : List (List A × B)) : rs.length ≤ (normal (word rs)).length := by
    induction rs with
    | nil => simp
    | cons p r ih => change _ ≤ (normal (plain p.1++Sum.inr p.2::word r)).length
                     rw [gap,List.length_append,List.length_cons]; simp; omega
  have eq (rs : List (List A × B)) : normal (word rs)=marks rs ↔
      normal (plain last)=[] ∧ ∀ p ∈ rs,normal (plain p.1)=[] := by
    induction rs with
    | nil => simp [word,marks]
    | cons p r ih =>
      change normal (plain p.1++Sum.inr p.2::word r)=Sum.inr p.2::marks r ↔ _; rw [gap]
      by_cases empty : normal (plain p.1)=[]
      · simp [empty,ih]
      · have b := lower r; have nz := List.length_pos_iff.mpr empty
        have no : normal (plain p.1)++Sum.inr p.2::normal (word r) ≠ Sum.inr p.2::marks r := by
          intro e; have l := congrArg List.length e; simp [marks] at l; omega
        simp [no,empty]
  refine ⟨⟨attain _,ok _,fun s r c => (unchanged s c).symm.trans (invariant r).symm⟩,?_⟩
  rw [←eq]; exact ⟨fun h => (invariant h).trans (unchanged _ (markerClean _)),fun e => e ▸ attain _⟩

end BarrierErase
