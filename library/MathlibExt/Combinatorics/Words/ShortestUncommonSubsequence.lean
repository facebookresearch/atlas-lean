/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Shortest one-sided subsequence witnesses -/

@[expose] public section
namespace Uncommon
open Finset

/-- **Consuming a letter returns the suffix strictly after its earliest occurrence.**
Failure means the letter does not occur at all.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
subsequences of words. Defined here. -/
def consume {A : Type*} [DecidableEq A] (a : A) : List A → Option (List A)
  | [] => none | b::y => if a=b then some y else consume a y

/-- **The shortest members of a finite word family are kept together, including all ties.**
An empty family returns no candidates.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the word-subsequence setting. Defined here. -/
def trim {A : Type*} (C : Finset (List A)) :=
  C.filter (fun w => ∀ u ∈ C,w.length≤u.length)

/-- **The separator family chooses shortest spellings rather than shortest embeddings.**
At a first input letter the search can skip that position or use it and advance past
the earliest equal position in the other word. A missing letter itself is a candidate.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
subsequences. Defined here. -/
def best {A : Type*} [DecidableEq A] : List A → List A → Finset (List A)
  | [],_ => ∅
  | a::s,y => trim (best s y ∪ match consume a y with
      | none => {[a]} | some v => (best s v).image (List.cons a))

/-- **The finite recursion returns every shortest distinguishing subsequence and no others.**
A word must embed in the first input but not in the second. The answer is empty exactly
when the first input itself embeds in the second. Equal-length ties are retained once
per distinct spelling even when an input contains repeated letters.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deletion-based subsequences. Proved here. -/
theorem shortest {A : Type*} [DecidableEq A] (x y : List A) :
    let sep := fun (s t w : List A) => w.Sublist s ∧ ¬w.Sublist t
    (∀ w,w ∈ best x y ↔ sep x y w ∧ ∀ v,sep x y v → w.length≤v.length) ∧
    (best x y=∅ ↔ x.Sublist y) := by
  intro sep
  have greedy (a : A) (u y : List A) : (a::u).Sublist y ↔
      ∃ v,consume a y=some v ∧ u.Sublist v := by
    induction y with
    | nil => simp [consume]
    | cons b y ih => by_cases e : a=b
                     · subst b; simp [consume]
                     · rw [List.sublist_cons_iff]; simp [consume,e,ih]
  have good (s t : List A) : (∀ w ∈ best s t,sep s t w) ∧
      ∀ w,sep s t w → ∃ v ∈ best s t,v.length≤w.length := by
    induction s generalizing t with
    | nil => simp [best,sep]
    | cons a s ih =>
      let added := match consume a t with
        | none => ({[a]} : Finset (List A)) | some v => (best s v).image (List.cons a)
      let C := best s t ∪ added
      have feasible (w : List A) (m : w ∈ C) : sep (a::s) t w := by
        rcases mem_union.mp m with old|new
        · have ⟨sub,no⟩ := (ih t).1 w old; exact ⟨sub.cons _,no⟩
        · dsimp only [added] at new; cases e : consume a t with
          | none => simp only [e, mem_singleton] at new; subst w
                    exact ⟨(List.nil_sublist s).cons_cons _,by simp [greedy,e]⟩
          | some v => rw [e] at new; obtain ⟨u,um,rfl⟩ := mem_image.mp new
                      have ⟨sub,no⟩ := (ih v).1 _ um; exact ⟨sub.cons_cons _,by simpa [greedy,e]⟩
      have dominates (w : List A) (m : sep (a::s) t w) : ∃ v ∈ C,v.length≤w.length := by
        rcases List.sublist_cons_iff.mp m.1 with old|⟨u,rfl,sub⟩
        · obtain ⟨v,vm,vh⟩ := (ih t).2 w ⟨old,m.2⟩; exact ⟨v,mem_union_left _ vm,vh⟩
        · cases e : consume a t with
          | none => exact ⟨[a],mem_union_right _ (by simp [added,e]),by simp⟩
          | some v => have no : ¬u.Sublist v := by simpa [greedy,e] using m.2
                      obtain ⟨z,zm,b⟩ := (ih v).2 u ⟨sub,no⟩
                      exact ⟨a::z,mem_union_right _ (by simp [added,e,zm]),by simp; omega⟩
      change (∀ w ∈ trim C,_) ∧ _; constructor
      · intro w wm; exact feasible w (mem_filter.mp wm).1
      · intro w wm; obtain ⟨z,zm,b⟩ := dominates w wm
        obtain ⟨v,vm,lo⟩ := exists_min_image C List.length ⟨z,zm⟩
        exact ⟨v,mem_filter.mpr ⟨vm,lo⟩,(lo z zm).trans b⟩
  have allMin (s t : List A) (w) (ok : sep s t w) (lo : ∀ z,sep s t z → w.length≤z.length) :
      w ∈ best s t := by
    induction s generalizing t w with
    | nil => have eq := List.sublist_nil.mp ok.1; exact (ok.2 (eq ▸ List.nil_sublist _)).elim
    | cons a s ih =>
      rw [best]; apply mem_filter.mpr; constructor
      · rcases List.sublist_cons_iff.mp ok.1 with old|⟨u,rfl,sub⟩
        · apply mem_union_left; apply ih t w ⟨old,ok.2⟩; intro v h; exact lo v ⟨h.1.cons _,h.2⟩
        · apply mem_union_right; cases e : consume a t with
          | none => have lw := lo [a] ⟨(List.nil_sublist s).cons_cons _,by simp [greedy,e]⟩
                    change u.length+1≤1 at lw
                    have nil : u=[] := List.length_eq_zero_iff.mp (by omega)
                    simp [nil]
          | some v => have no : ¬u.Sublist v := by simpa [greedy,e] using ok.2
                      apply mem_image.mpr; refine ⟨u,ih v u ⟨sub,no⟩ ?_,rfl⟩; intro z h
                      have b := lo (a::z) ⟨h.1.cons_cons _,by simpa [greedy,e] using h.2⟩
                      simpa using b
      · intro z zm; apply lo; rcases mem_union.mp zm with old|new
        · have h := (good s t).1 z old; exact ⟨h.1.cons _,h.2⟩
        · cases e : consume a t with
          | none => rw [e] at new; simp only [mem_singleton] at new; subst z
                    exact ⟨(List.nil_sublist s).cons_cons _,by simp [greedy,e]⟩
          | some v => rw [e] at new; obtain ⟨u,um,rfl⟩ := mem_image.mp new
                      have h := (good s v).1 u um
                      exact ⟨h.1.cons_cons _,by simpa [greedy,e] using h.2⟩
  constructor
  · intro w; constructor
    · intro wm; have sw := (good x y).1 w wm
      have minimize : ∀ v ∈ best x y,w.length≤v.length := by
        cases x with
        | nil => simp [best] at wm
        | cons a s => intro v vm; exact (mem_filter.mp wm).2 v (mem_filter.mp vm).1
      exact ⟨sw,fun z m => by obtain ⟨v,vm,b⟩ := (good x y).2 z m; exact (minimize v vm).trans b⟩
    · rintro ⟨sw,h⟩; exact allMin x y w sw h
  · constructor
    · intro eq; by_contra no; obtain ⟨v,vm,_⟩ := (good x y).2 x ⟨List.Sublist.refl _,no⟩
      simp [eq] at vm
    · intro sub; apply eq_empty_iff_forall_notMem.mpr; intro v vm; have h := (good x y).1 v vm
      exact h.2 (h.1.trans sub)

end Uncommon
