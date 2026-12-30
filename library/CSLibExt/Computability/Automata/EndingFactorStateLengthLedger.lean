/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Length mass of accepted factors at their right endpoints -/

@[expose] public section
namespace FactorLedger
open Finset

/-- **List all nonempty suffixes in decreasing order of length.**
Each entry corresponds to a starting position, and all entries end at the final input
position. The empty input has no such entry.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
finite-state evaluation, pp. 3–4; Lecture 4, Exercise 6(g–h), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source treats
DFA runs and substring operations. Defined here. -/
def endings {A : Type*} : List A → List (List A)
  | [] => [] | a::w => (a::w)::endings w

/-- **Update step for the count and length-sum table.**
For a finite DFA, a table $F$ of pairs and a symbol $a$, the pair at $q$ adds up the pairs of
$F$ over the states $p$ with `M.step p a = q`, with each second coordinate increased by the
first, plus one in each coordinate when `M.step M.start a = q`. `inventory` evaluates the
fold of this step over a word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
finite-state evaluation, pp. 3–4; Lecture 4, Exercise 6(g–h), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source treats
DFA runs and substring operations. Defined here. -/
def advance {A Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q) (F : Q → Nat × Nat)
    (a : A) (q : Q) : Nat × Nat :=
  let seed := (decide (M.step M.start a=q)).toNat
  (seed+∑ p, if M.step p a=q then (F p).1 else 0,
   seed+∑ p, if M.step p a=q then (F p).2+(F p).1 else 0)

/-- **The streaming ledger recovers the exact count and length sum at each state.**
Folding `advance` over a word from the all-zero table gives, at each state `q`, the number of
nonempty suffixes `u` of the word with `M.eval u = q`, and the sum of their lengths. Suffixes
are counted as entries of `endings w`, one per starting position, not as distinct words.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
finite-state evaluation, pp. 3–4; Lecture 4, Exercise 6(g–h), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source treats
DFA runs and substring operations. Proved here. -/
theorem inventory {A Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q) (w : List A) (q : Q) :
    (w.foldl (advance M) (fun _ => (0,0))) q=
      (((endings w).filter (fun u => decide (M.eval u=q))).length,
       (((endings w).filter (fun u => decide (M.eval u=q))).map List.length).sum) := by
  let bin (L : List (List A)) (f : List A → Nat) (p : Q) :=
    (L.map (fun s => if M.eval s=p then f s else 0)).sum
  have push (L : List (List A)) (a : A) (f : List A → Nat) (q : Q) :
      (∑ p, if M.step p a=q then bin L f p else 0)=
      (L.map (fun s => if M.step (M.eval s) a=q then f s else 0)).sum := by
    induction L with
    | nil => simp [bin]
    | cons s L ih =>
      have one : (∑ p, if M.step p a=q then (if M.eval s=p then f s else 0) else 0)=
          (if M.step (M.eval s) a=q then f s else 0) := by
        rw [Finset.sum_eq_single (M.eval s)] <;> simp_all [eq_comm]
      simp only [bin,List.map_cons,List.sum_cons] at ih ⊢
      simp_rw [ite_add_zero]; rw [sum_add_distrib]; simp_all
  have plus (L : List (List A)) (p : Q) :
      bin L List.length p+bin L (fun _ => 1) p=bin L (fun u => u.length+1) p := by
    induction L with
    | nil => simp [bin]
    | cons x L ih => by_cases e : M.eval x=p <;> simp_all [bin]; omega
  have snoc (s : List A) (a : A) : endings (s++[a])=(endings s).map (·++[a])++[[a]] := by
    induction s <;> simp_all [endings]
  have exactF (s : List A) : s.foldl (advance M) (fun _ => (0,0))=fun p =>
      (bin (endings s) (fun _ => 1) p,bin (endings s) List.length p) := by
    induction s using List.reverseRecOn with
    | nil => funext p; simp [bin,endings]
    | append_singleton s a ih =>
      funext p
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,ih,advance,plus,push,snoc]
      simp only [Bool.toNat, cond_eq_ite, decide_eq_true_eq, DFA.eval, List.map_append,
        List.map_map, Function.comp_def, DFA.evalFrom_of_append, DFA.evalFrom_cons,
        DFA.evalFrom_nil, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, add_zero, Nat.add_comm, List.length_append, List.length_cons,
        List.length_nil, zero_add, Prod.mk.injEq, Nat.add_left_cancel_iff, bin]
      exact ⟨rfl,rfl⟩
  rw [exactF]; generalize endings w=L; induction L with
  | nil => simp [bin]
  | cons x L ih => by_cases e : M.eval x=q <;> simp_all [bin]; omega

/-- **Summing over accepting states gives the count and length mass for the current prefix.**
A finite DFA with decidable state equality and decidable final-state membership supplies
two numbers: the number of its accepted nonempty suffixes and the sum of their lengths.
Each starting position counts independently, and both numbers vanish on the empty word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
finite-state evaluation, pp. 3–4; Lecture 4, Exercise 6(g–h), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source treats
DFA runs and substring operations. Proved here. -/
theorem accepted {A Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q)
    [DecidablePred (· ∈ M.accept)] (w : List A) :
    let F := w.foldl (advance M) (fun _ => (0,0))
    let yes := (endings w).filter (fun x => decide (M.eval x ∈ M.accept))
    (∑ q, if q ∈ M.accept then (F q).1 else 0)=yes.length ∧
      (∑ q, if q ∈ M.accept then (F q).2 else 0)=(yes.map List.length).sum := by
  intro F ys
  let row (L : List (List A)) (q : Q) := L.filter (fun v => decide (M.eval v=q))
  have group (L : List (List A)) (f : List A → Nat) :
      (∑ q, if q ∈ M.accept then ((row L q).map f).sum else 0)=
        ((L.filter (fun x => decide (M.eval x ∈ M.accept))).map f).sum := by
    induction L with
    | nil => simp [row]
    | cons x L ih =>
      have one : (∑ q, if q ∈ M.accept then (if M.eval x=q then f x else 0) else 0)=
          (if M.eval x ∈ M.accept then f x else 0) := by
        rw [Finset.sum_eq_single (M.eval x)] <;> simp_all [eq_comm]
      have entry (q : Q) : ((row (x::L) q).map f).sum=
          (if M.eval x=q then f x else 0)+((row L q).map f).sum := by
        by_cases e : M.eval x=q <;> simp [row,e]
      simp_rw [entry,ite_add_zero]; rw [sum_add_distrib,one,ih]
      by_cases e : M.eval x ∈ M.accept <;> simp [e]
  have table (q : Q) :
      F q=((row (endings w) q).length,((row (endings w) q).map List.length).sum) :=
    inventory M w q
  simp only [table]; exact ⟨by simpa [ys] using group (endings w) (fun _ => 1),group ..⟩

end FactorLedger
