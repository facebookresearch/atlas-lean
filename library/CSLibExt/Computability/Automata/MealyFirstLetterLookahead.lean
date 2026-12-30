/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Transducers.Sequential
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Delayed recovery of the first input of a Mealy machine -/

@[expose] public section
namespace FirstLook
open Finset Cslib.Automata

/-- **A surviving state pair can emit identical outputs for the specified number of clocks.**
The two input continuations are independent, not required to contain the same letters.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
word runs from a state, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
letter-by-letter runs. Defined here. -/
def live {Q A B : Type*} [Fintype Q] [Fintype A] [DecidableEq Q] [DecidableEq B]
    (M : MealyMachine Q A B) : Nat → Finset (Q × Q)
  | 0 => univ
  | n+1 => univ.filter (fun p => ∃ a b : A,(M.step p.1 a).2=(M.step p.2 b).2 ∧
      ((M.step p.1 a).1,(M.step p.2 b).1) ∈ live M n)

/-- **Lookahead succeeds when no different first letters can begin indistinguishable words.**
The number of additional outputs is counted after the output on the first letter.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
word runs from a state, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic runs. Defined here. -/
def Clear {Q A B : Type*} (M : MealyMachine Q A B) (n : Nat) : Prop :=
  ∀ a b : A,∀ u v : List A,u.length=n → v.length=n →
    M.runOut M.start (a::u)=M.runOut M.start (b::v) → a=b

/-- **Finite lookahead is sufficient exactly when no infinite ambiguous output trace exists.**
Starting at the known state, compare different first input letters with equal outputs.
For each successor pair the extra outputs can still agree for $n$ clocks exactly when
that pair survives $n$ continuation tests. The square of the state count suffices: a
pair still surviving then can continue forever, with a concrete choice of both input
letters and successor states at every further clock. The input alphabet may be empty.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
word runs from a state, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the word-run model. Proved here. -/
theorem horizon {Q A B : Type*} [Fintype Q] [Fintype A] [DecidableEq Q] [DecidableEq B]
    (M : MealyMachine Q A B) :
    let N := Fintype.card (Q × Q)
    let ambiguous := ∃ a b : A,a≠b ∧ (M.step M.start a).2=(M.step M.start b).2 ∧
      ∃ p : Nat → Q × Q,∃ s : Nat → A × A,p 0=((M.step M.start a).1,(M.step M.start b).1) ∧
        ∀ i,(M.step (p i).1 (s i).1).2=(M.step (p i).2 (s i).2).2 ∧
          p (i+1)=((M.step (p i).1 (s i).1).1,(M.step (p i).2 (s i).2).1)
    (∀ n,Clear M n ↔ ∀ a b : A,(M.step M.start a).2=(M.step M.start b).2 →
      ((M.step M.start a).1,(M.step M.start b).1) ∈ live M n → a=b) ∧
    ((∃ n,Clear M n) ↔ Clear M N) ∧ (Clear M N ↔ ¬ambiguous) := by
  classical
  intro N ambiguous
  have step {p : Q × Q} {n} : p ∈ live M (n+1) ↔ ∃ a b : A,
      (M.step p.1 a).2=(M.step p.2 b).2 ∧ ((M.step p.1 a).1,(M.step p.2 b).1) ∈ live M n := by
    simp [live]
  have words (n) (p : Q × Q) : p ∈ live M n ↔ ∃ u v : List A,u.length=n ∧ v.length=n ∧
      M.runOut p.1 u=M.runOut p.2 v := by
    induction n generalizing p with
    | zero => simp [live,MealyMachine.runOut,MealyMachine.runFrom]
    | succ n ih => rw [step]; constructor
                   · rintro ⟨a,b,out,m⟩; obtain ⟨u,v,lu,lv,eq⟩ := (ih _).1 m
                     exact ⟨a::u,b::v,by simp [lu],by simp [lv],by simp [M.runOut_cons,out,eq]⟩
                   · rintro ⟨u,v,lu,lv,eq⟩
                     cases u with | nil => simp at lu | cons a u =>
                      cases v with | nil => simp at lv | cons b v =>
                       simp only [M.runOut_cons,List.cons.injEq] at eq
                       exact ⟨a,b,eq.1,(ih _).2 ⟨u,v,by simpa using lu,by simpa using lv,eq.2⟩⟩
  have test (n) : Clear M n ↔ ∀ a b : A,(M.step M.start a).2=(M.step M.start b).2 →
      ((M.step M.start a).1,(M.step M.start b).1) ∈ live M n → a=b := by
    constructor
    · intro h a b out m; obtain ⟨u,v,lu,lv,e⟩ := (words _ _).1 m
      exact h a b u v lu lv (by simpa [M.runOut_cons,out] using e)
    · intro h a b u v lu lv e; simp only [M.runOut_cons,List.cons.injEq] at e
      exact h a b e.1 ((words _ _).2 ⟨u,v,lu,lv,e.2⟩)
  have down (n) : live M (n+1) ⊆ live M n := by
    induction n with
    | zero => exact subset_univ _
    | succ n ih => intro p h; obtain ⟨a,b,o,m⟩ := step.1 h; exact step.2 ⟨a,b,o,ih m⟩
  have fixed {k} (e : live M (k+1)=live M k) (d) : live M (k+d)=live M k := by
    induction d with
    | zero => rfl
    | succ d ih => ext p; rw [Nat.add_succ,step,←e]; conv_rhs => rw [step]
                   simp only [ih]
  have stable : live M (N+1)=live M N := by
    by_contra no
    have strict (k) (le : k≤N) : (live M (k+1)).card<(live M k).card := by
      apply card_lt_card; apply Finset.ssubset_iff_subset_ne.mpr; refine ⟨down k,?_⟩
      intro eq; have a := fixed eq (N-k); have b := fixed eq (N+1-k)
      apply no; convert b.trans a.symm using 2 <;> omega
    have bound (k) (h : k≤N+1) : (live M k).card+k≤N := by
      induction k with | zero => simp [N,live] | succ k ih => have := strict k (by omega); omega
    have := bound (N+1) le_rfl; omega
  have sub (n) : live M N ⊆ live M n := by
    by_cases h : n≤N
    · exact (antitone_nat_of_succ_le down) h
    · rw [show n=N+(n-N) by omega,fixed stable]
  refine ⟨test,⟨fun ⟨n,h⟩ => (test N).2 (fun a b e m => (test n).1 h a b e (sub n m)),
    fun h => ⟨N,h⟩⟩,?_⟩
  constructor
  · rintro clear ⟨a,b,ne,o,p,s,init,next⟩
    have ok (n i) : p i ∈ live M n := by
      induction n generalizing i with
      | zero => simp [live]
      | succ n ih => exact step.2 ⟨(s i).1,(s i).2,(next i).1,(next i).2 ▸ ih (i+1)⟩
    exact ne ((test N).1 clear a b o (init ▸ ok N 0))
  · intro no; apply (test N).2; intro a b o m; by_contra ne
    have keep (p : live M N) : ∃ x y : A,(M.step p.val.1 x).2=(M.step p.val.2 y).2 ∧
        ((M.step p.val.1 x).1,(M.step p.val.2 y).1) ∈ live M N :=
      step.1 (by rw [stable]; exact p.property)
    choose x y equal mem using keep
    let nxt (p : live M N) : live M N := ⟨_,mem p⟩
    let path (i : Nat) := nxt^[i] ⟨_,m⟩
    apply no; refine ⟨a,b,ne,o,fun i => (path i).val,fun i => (x (path i),y (path i)),rfl,?_⟩
    intro i; exact ⟨equal _,by simp only [path,Function.iterate_succ_apply']; rfl⟩

end FirstLook
