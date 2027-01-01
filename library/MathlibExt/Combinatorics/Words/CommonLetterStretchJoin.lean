/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Forall2
public import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic

/-! # The intersection of two letter-stretch cones -/

@[expose] public section
namespace StretchJoin

/-- **Spelling a run list.** A list of pairs $(a_1,n_1),\dots,(a_k,n_k)$ spells the word
$a_1^{n_1+1}a_2^{n_2+1}\cdots a_k^{n_k+1}$: each pair gives its letter repeated one more time
than its count, and the empty list spells the empty word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§§1.1–1.2, words and concatenation, p. 2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
words and concatenation. Defined here. -/
def spell {A : Type*} : List (A × Nat) → List A
  | [] => [] | (a,n)::s => List.replicate (n+1) a++spell s

/-- **Run encoding records maximal consecutive blocks of identical letters.**
The stored number is one less than the actual length, so no block disappears on decoding.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§§1.1–1.2, words and concatenation, p. 2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite words. Defined here. -/
def runs {A : Type*} [DecidableEq A] : List A → List (A × Nat)
  | [] => [] | a::s => match runs s with
    | [] => [(a,0)] | (b,n)::u => if a=b then (a,n+1)::u else (a,0)::(b,n)::u

/-- **A literal stretch replaces each individual occurrence by a positive run of that letter.**
There are no insertions of a different letter and no deletions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§§1.1–1.2, words and concatenation, p. 2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the concatenation operation. Defined here. -/
inductive Grows {A : Type*} : List A → List A → Prop
  | nil : Grows [] []
  | cons {w v : List A} (a : A) (extra : Nat) (h : Grows w v) :
    Grows (a::w) (List.replicate (extra+1) a++v)

/-- **The merge of compatible run lists takes the larger count at each matching letter.**
Different run letters or an unmatched tail make the merge undefined.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§§1.1–1.2, words and concatenation, p. 2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
words over an alphabet. Defined here. -/
def merge {A : Type*} [DecidableEq A] : List (A × Nat) → List (A × Nat) → Option (List (A × Nat))
  | [],[] => some [] | [],_::_ | _::_,[] => none
  | (a,i)::u,(b,j)::v => if a=b then (merge u v).map ((a,max i j)::·) else none

/-- **All common stretches form exactly one cone or the empty family.**
For two finite words over the same alphabet, a common stretch exists precisely when
their sequences of run letters agree. When it exists,
the runwise maximum spells the least common stretch and every other one grows from it.
The empty word is compatible only with itself. The statement concerns actual strings,
not a chosen alignment between occurrences.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§§1.1–1.2, words and concatenation, p. 2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
finite words and concatenation. Proved here. -/
theorem joinLaw {A : Type*} [DecidableEq A] (x y : List A) :
    let m := merge (runs x) (runs y)
    (m.isSome ↔ (runs x).map Prod.fst=(runs y).map Prod.fst) ∧
    (∀ z,Grows x z ∧ Grows y z ↔ ∃ r,m=some r ∧ Grows (spell r) z) ∧
    ∀ r,m=some r → Grows x (spell r) ∧ Grows y (spell r) := by
  intro m
  let le (p q : A × Nat) := p.1=q.1 ∧ p.2≤q.2
  let bump (a : A) (n : Nat) (s : List (A × Nat)) := match s with
    | [] => [(a,n)] | (b,k)::u => if a=b then (a,k+n+1)::u else (a,n)::(b,k)::u
  have prepend (a : A) (n : Nat) (z : List A) :
      runs (List.replicate (n+1) a++z)=bump a n (runs z) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.cons_append,runs,ih]; cases runs z with
      | nil => simp [bump]
      | cons p u => obtain ⟨b,k⟩ := p; by_cases e : a=b <;> simp [bump,e,Nat.add_assoc]
  have decoded (z : List A) : spell (runs z)=z := by
    induction z with
    | nil => rfl
    | cons a z ih => rw [runs]; cases e : runs z with
      | nil => rw [e] at ih; simpa [spell] using congrArg (a::·) ih
      | cons p u => obtain ⟨b,n⟩ := p; rw [e] at ih; by_cases same : a=b
                    · subst b; simpa [spell,List.replicate_succ] using congrArg (a::·) ih
                    · simpa [spell,same] using congrArg (a::·) ih
  have grows (u v : List (A × Nat)) (h : List.Forall₂ le u v) : Grows (spell u) (spell v) := by
    induction h with
    | nil => exact .nil
    | @cons p q u v pq _ ih =>
      obtain ⟨a,i⟩ := p; obtain ⟨b,j⟩ := q; obtain ⟨e,ij⟩ := pq; change a=b at e; subst a
      have copies (i j : Nat) (h : i≤j) :
          Grows (List.replicate (i+1) b++spell u) (List.replicate (j+1) b++spell v) := by
        induction i generalizing j with
        | zero => simpa using Grows.cons b j ih
        | succ i it => cases j with
          | zero => omega
          | succ j => simpa [List.replicate_succ] using Grows.cons b 0 (it j (by omega))
      exact copies i j ij
  have paired (a : A) (n : Nat) {u v} (h : List.Forall₂ le u v) :
      List.Forall₂ le (bump a 0 u) (bump a n v) := by
    cases h with
    | nil => exact .cons ⟨rfl,Nat.zero_le _⟩ .nil
    | @cons p q U V pq tail =>
      obtain ⟨b,i⟩ := p; obtain ⟨c,j⟩ := q; obtain ⟨eq,le'⟩ := pq; change b=c at eq; subst c
      change i≤j at le'; by_cases same : a=b
      · subst b; simp only [bump,eq_self,ite_true]; exact .cons ⟨rfl,by dsimp; omega⟩ tail
      · simp only [bump,ite_eq_right same]; exact .cons ⟨rfl,Nat.zero_le _⟩ (.cons ⟨rfl,le'⟩ tail)
  have enc {u v : List A} (h : Grows u v) : List.Forall₂ le (runs u) (runs v) := by
    induction h with
    | nil => exact .nil
    | @cons w z a n _ ih =>
      change List.Forall₂ le (runs (List.replicate (0+1) a++w)) _
      rw [prepend,prepend]; exact paired a n ih
  have compatible (u v : List (A × Nat)) : (merge u v).isSome ↔ u.map Prod.fst=v.map Prod.fst := by
    induction u generalizing v with
    | nil => cases v <;> simp [merge]
    | cons p u ih => obtain ⟨a,i⟩ := p; cases v with
      | nil => simp [merge]
      | cons q v => obtain ⟨b,j⟩ := q; by_cases e : a=b <;> simp [merge,e,ih]
  have upper {u v t : List (A × Nat)} (h : List.Forall₂ le u t) (k : List.Forall₂ le v t) :
      ∃ r,merge u v=some r ∧ List.Forall₂ le r t := by
    induction h generalizing v with
    | nil => cases k; exact ⟨[],rfl,.nil⟩
    | @cons p q u t pq _ ih => cases k with
      | @cons s _ v _ sq tail =>
        obtain ⟨r,eq,ok⟩ := ih tail; obtain ⟨a,i⟩ := p; obtain ⟨b,j⟩ := q; obtain ⟨c,k⟩ := s
        obtain ⟨e,ij⟩ := pq; obtain ⟨g,kj⟩ := sq; change a=b at e; change c=b at g; subst a; subst c
        exact ⟨(b,max i k)::r,by simp [merge,eq],.cons ⟨rfl,max_le ij kj⟩ ok⟩
  have lower {u v r : List (A × Nat)} (h : merge u v=some r) :
      List.Forall₂ le u r ∧ List.Forall₂ le v r := by
    induction u generalizing v r with
    | nil => cases v with
      | nil => have eq : []=r := Option.some.inj h; subst r; exact ⟨.nil,.nil⟩
      | cons p v => simp [merge] at h
    | cons p u ih => obtain ⟨a,i⟩ := p; cases v with
      | nil => simp [merge] at h
      | cons q v => obtain ⟨b,j⟩ := q; by_cases eq : a=b; swap; · simp [merge,eq] at h
                    subst b; cases e : merge u v with
                    | none => simp [merge,e] at h
                    | some z => have rEq : (a,max i j)::z=r := by simpa [merge,e] using h
                                subst r; obtain ⟨L,R⟩ := ih e
                                exact ⟨.cons ⟨rfl,le_max_left ..⟩ L,.cons ⟨rfl,le_max_right ..⟩ R⟩
  have trans {u v w : List A} (a : Grows u v) (b : Grows v w) : Grows u w := by
    have compose {r s z} (h : List.Forall₂ le r s) (k : List.Forall₂ le s z) :
        List.Forall₂ le r z := by
      induction h generalizing z with
      | nil => exact k
      | cons pq _ ih => cases k with
        | cons qr _ => exact .cons ⟨pq.1.trans qr.1,pq.2.trans qr.2⟩ (ih ‹_›)
    simpa only [decoded] using grows _ _ (compose (enc a) (enc b))
  have vals (r) (eq : m=some r) : Grows x (spell r) ∧ Grows y (spell r) := by
    obtain ⟨L,R⟩ := lower eq; exact ⟨decoded x ▸ grows _ _ L,decoded y ▸ grows _ _ R⟩
  refine ⟨compatible _ _,?_,vals⟩; intro z; constructor
  · rintro ⟨a,b⟩; obtain ⟨r,eq,h⟩ := upper (enc a) (enc b)
    exact ⟨r,eq,decoded z ▸ grows _ _ h⟩
  · rintro ⟨r,eq,h⟩; exact ⟨trans (vals r eq).1 h,trans (vals r eq).2 h⟩

end StretchJoin
