/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.End
public import Mathlib.Computability.DFA
import Mathlib.Tactic

/-! # Anonymous endpoint comparisons at equal word lengths -/

@[expose] public section
namespace CollisionClock

/-- **A word ends at the state obtained by following its letters in their written order.**
Each letter has a total deterministic state update. The empty word stays at the supplied
state, and neither state names nor output colors are added to the transcript.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transition words, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic word transitions. This is Mathlib's `DFA.evalFrom` for the step
function built from `d`; the accepting set plays no role. -/
abbrev endpoint {A Q : Type*} (d : A → Q → Q) (q : Q) (w : List A) : Q :=
  (⟨fun x a => d a x, q, ∅⟩ : DFA A Q).evalFrom q w

-- Mathlib's `DFA.evalFrom_of_append`, read through `endpoint`.
private theorem cat {A Q : Type*} (d : A → Q → Q) (q : Q) (a b : List A) :
    endpoint d q (a++b) = endpoint d (endpoint d q a) b :=
  DFA.evalFrom_of_append _ q a b

private theorem clock {A Q : Type*} (d : A → Q → Q) (q : Q) (a : A) (b : Equiv.Perm Q)
    (tick : d a = b) (k : ℕ) : endpoint d q (List.replicate k a) = (b ^ k) q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]; change endpoint d (d a q) (List.replicate k a) = _
    rw [ih,tick,pow_succ]; rfl

private theorem fill {A Q : Type*} (d : A → Q → Q) (q : Q) (a : A) (b : Equiv.Perm Q)
    (tick : d a = b) (h : ℕ) (all : ∀ x, ∃ w, w.length = h ∧ endpoint d q w = x) (k : ℕ) (x : Q) :
    ∃ w, w.length = h + k ∧ endpoint d q w = x := by
  obtain ⟨w,len,atX⟩:=all ((b ^ k).symm x)
  exact ⟨w++List.replicate k a,by simp [len],by rw [cat,clock d _ a b tick,atX]; simp⟩

private theorem extend {A Q : Type*} (d : A → Q → Q) (q : Q) (a : A) (b : Equiv.Perm Q)
    (tick : d a = b) (P : ℕ) (reset : b ^ P = 1) (w : List A) (k : ℕ) :
    endpoint d q (w++List.replicate (P * k) a) = endpoint d q w := by
  rw [cat,clock d _ a b tick,pow_mul,reset,one_pow]; rfl

private theorem matchFibers {S Q R : Type*} (f : S → Q) (g : S → R) (full : Function.Surjective f)
    (onto : Function.Surjective g) (eq : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ e : Q ≃ R, ∀ s, e (f s) = g s := by
  classical
  choose rep hit using full; let F := fun x => g (rep x)
  have respects s : F (f s) = g s := (eq _ _).mp (hit _)
  refine ⟨Equiv.ofBijective F ⟨?_,?_⟩,respects⟩
  · intro x y same; simpa only [hit] using (eq _ _).mpr same
  · intro y; obtain ⟨s,rfl⟩:=onto y; exact ⟨_,respects s⟩

/-- **Equal-length collision reports determine exactly a periodic family of state relabellings.**
Two deterministic machines have finite state rosters, the same input alphabet and marked
starts. A designated letter acts as a permutation in each machine. At one common horizon
every state in each machine is reachable from its own start by a word of exactly that
length. The observer compares endpoints only within a fixed word length and sees no names.
The two machines give identical collision answers at every length exactly when their states
can be matched by bijections depending on time, recurring after the product of the two tick
orders. The time-zero map matches the starts, and every letter intertwines consecutive maps
on every state. No bijection independent of time is required.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transition words, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic transitions. The periodic matching criterion is local. Proved here. -/
theorem criterion {A Q R : Type*} [Finite Q] [Finite R] (d : A → Q → Q) (e : A → R → R)
    (q : Q) (r : R) (a : A) (b : Equiv.Perm Q) (c : Equiv.Perm R) (da : d a = b) (ea : e a = c)
    (h : ℕ) (fq : ∀ x, ∃ w, w.length = h ∧ endpoint d q w = x)
    (fr : ∀ x, ∃ w, w.length = h ∧ endpoint e r w = x) :
    let P := orderOf b * orderOf c
    (∀ u v, u.length = v.length →
      (endpoint d q u = endpoint d q v ↔ endpoint e r u = endpoint e r v)) ↔
      ∃ F : ℕ → (Q ≃ R), F 0 q = r ∧ (∀ n, F (n + P) = F n) ∧
        ∀ n t x, F (n + 1) (d t x) = e t (F n x) := by
  classical
  intro P
  have pos : 0 < P := Nat.mul_pos (orderOf_pos _) (orderOf_pos _)
  have bp : b ^ P = 1 := by dsimp only [P]; rw [pow_mul,pow_orderOf_eq_one,one_pow]
  have cp : c ^ P = 1 := by dsimp only [P]; rw [Nat.mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]
  constructor
  · intro same
    have modEq (u v : List A) (ph : u.length % P = v.length % P) :
        endpoint d q u = endpoint d q v ↔ endpoint e r u = endpoint e r v := by
      have l : u.length + P * (v.length / P) = v.length + P * (u.length / P) := by
        have x:=Nat.mod_add_div u.length P; have y:=Nat.mod_add_div v.length P; omega
      have s:=same (u++List.replicate (P * (v.length / P)) a)
        (v++List.replicate (P * (u.length / P)) a)
        (by simpa only [List.length_append,List.length_replicate] using l)
      simpa only [extend d q a b da P bp,extend e r a c ea P cp] using s
    let S := fun n => {w : List A // w.length % P = n % P}
    have choices (n : ℕ) : ∃ F : Q ≃ R, ∀ w : S n, F (endpoint d q w.val) = endpoint e r w.val := by
      have length : h ≤ n % P + P * h := by have z:=Nat.mul_le_mul_right h pos; omega
      let k := n % P + P * h - h
      have phase : (h + k) % P = n % P := by
        have l : h + k = n % P + P * h := by dsimp [k]; omega
        rw [l,Nat.add_mul_mod_self_left,Nat.mod_mod]
      apply matchFibers (fun w : S n => endpoint d q w.val) (fun w => endpoint e r w.val)
      · intro x; obtain ⟨w,l,atX⟩:=fill d q a b da h fq k x; exact ⟨⟨w,l ▸ phase⟩,atX⟩
      · intro x; obtain ⟨w,l,atX⟩:=fill e r a c ea h fr k x; exact ⟨⟨w,l ▸ phase⟩,atX⟩
      · intro w v; exact modEq _ _ (w.property.trans v.property.symm)
    choose map ok using choices
    let F := fun n => map (n % P)
    have word w n (m : (w : List A).length % P = n % P) : F n (endpoint d q w) = endpoint e r w :=
      ok _ ⟨w,by simpa only [Nat.mod_mod] using m⟩
    refine ⟨F,word [] 0 rfl,fun n => by simp [F],?_⟩; intro n t x
    let k := n % P + P * h
    have le : h ≤ k := by dsimp only [k]; have z:=Nat.mul_le_mul_right h pos; omega
    obtain ⟨w,l,ex⟩:=fill d q a b da h fq (k - h) x
    have phase : w.length % P = n % P := by rw [l,show h + (k - h) = k by omega]; simp [k]
    have phase' : (w++[t]).length % P = (n + 1) % P := by
      simp only [List.length_append,List.length_singleton]; exact Nat.ModEq.add_right 1 phase
    have last:=word (w++[t]) (n + 1) phase'
    simp only [cat] at last
    change F (n + 1) (d t (endpoint d q w)) = e t (endpoint e r w) at last
    rw [←ex,word w n phase]; exact last
  · rintro ⟨F,base,_,step⟩
    have eval (u : List A) : F u.length (endpoint d q u) = endpoint e r u := by
      induction u using List.reverseRecOn with
      | nil => exact base
      | append_singleton u t ih => simp only [List.length_append,List.length_singleton,cat];
                                   change F (u.length + 1) (d t _) = e t _; rw [step,ih]
    intro u v len; have x:=eval u; have y:=eval v; rw [len] at x
    rw [←x,←y]; exact (F v.length).injective.eq_iff.symm

end CollisionClock
