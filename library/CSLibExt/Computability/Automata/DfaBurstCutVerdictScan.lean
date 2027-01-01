/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Acceptance counts across all half-open deletion cuts -/

@[expose] public section
namespace BurstScan
open Finset

/-- **The suffix test decides whether the remaining word is accepted from the given state.**
This is the decided membership in Mathlib's `DFA.acceptsFrom`.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
deterministic word evaluation. Defined here. -/
abbrev suffix {A Q : Type*} (M : DFA A Q) [DecidablePred (· ∈ M.accept)] (w : List A) (q : Q) :
    Bool :=
  decide (M.evalFrom q w ∈ M.accept)

/-- **The ledger adds up, over the right cuts, the recorded prefix states that the suffix accepts.**
Its total counts accepted cuts if the state vector holds the actual counts of prefix
states seen at earlier cut clocks, so zero for every state at the start. The current state is
included before the suffix is tested, so each empty deletion is considered once at every
clock, and it contributes only if it is accepted.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the DFA state action. Defined here. -/
def ledger {A Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q) [DecidablePred (· ∈ M.accept)] :
    List A → Q → (Q → Nat) → Nat
  | w,q,h =>
    let row := fun r => h r+if r=q then 1 else 0
    (∑ r,if suffix M w r then row r else 0)+match w with
      | [] => 0 | a::s => ledger M s (M.step q a) row

/-- **A backward pass stores the suffix test for each right cut.**
The first component is the test at the current cut. Each subsequent entry pairs the
next letter with the suffix test immediately after it.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
specifies the deterministic letter transitions. Defined here. -/
def tables {A Q : Type*} (M : DFA A Q) [DecidablePred (· ∈ M.accept)] :
    List A → (Q → Bool) × List (A × (Q → Bool))
  | [] => (fun q => decide (q ∈ M.accept),[])
  | a::s => let rows := tables M s
            (fun q => rows.1 (M.step q a),(a,rows.1)::rows.2)

/-- **The forward pass consumes the saved suffix tests in their cut order.**
The current prefix state enters the population before its dot product with the supplied
test. The scan consumes the list once, but applying each stored function can replay all
remaining transitions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the word action. Defined here. -/
def scan {A Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q) :
    List (A × (Q → Bool)) → (Q → Bool) → Q → (Q → Nat) → Nat
  | s,test,q,h =>
    let row := fun r => h r+if r=q then 1 else 0
    (∑ r,if test r then row r else 0)+match s with
      | [] => 0 | (a,t)::v => scan M v t (M.step q a) row

/-- **From zero counts, the scan of the saved tables counts the accepted indexed deletions.**
At a right cut after $j$ letters the left index can be any $i≤j$. Identical surviving
words from different cuts count separately, so distinct output words are not what is counted.
The empty input has one permitted cut pair, counted when it is accepted.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
deterministic runs. Proved here. -/
theorem census {A Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q)
    [DecidablePred (· ∈ M.accept)] (w : List A) (x : Q) :
    let rows := tables M w
    scan M rows.2 rows.1 x (fun _ => 0)=∑ j ∈ range (w.length+1),∑ i ∈ range (j+1),
      if M.evalFrom x (w.take i++w.drop j) ∈ M.accept then 1 else 0 := by
  let score (s : List A) (h : Q → Nat) := ∑ q,if suffix M s q then h q else 0
  have inc (s : List A) (h : Q → Nat) (x : Q) :
      score s (fun q => h q+if q=x then 1 else 0)=score s h+(if suffix M s x then 1 else 0) := by
    have single : (∑ q : Q,if q=x then (if suffix M s q then 1 else 0) else 0)=
        (if suffix M s x then 1 else 0) := by simp
    dsimp [score]; rw [←single]
    rw [←sum_add_distrib]; apply sum_congr rfl; intro q _; split_ifs <;> grind
  have gen (s : List A) (q) (h : Q → Nat) : ledger M s q h=
      ∑ j ∈ range (s.length+1),(score (s.drop j) h+∑ i ∈ range (j+1),
        if suffix M (s.drop j) (M.evalFrom q (s.take i)) then 1 else 0) := by
    induction s generalizing q h with
    | nil => change score [] (fun r => h r+if r=q then 1 else 0)+0=_; rw [inc]; simp
    | cons a s ih =>
      rw [ledger,ih]; simp only [List.length_cons]
      conv_rhs => rw [sum_range_succ' _ (s.length+1)]
      change score (a::s) (fun r => h r+if r=q then 1 else 0)+_=_
      rw [inc,add_comm]; simp only [List.drop_zero,List.drop_succ_cons,inc]
      congr 1; apply sum_congr rfl; intro j _
      rw [sum_range_succ' _ (j+1)]
      simp only [List.take_succ_cons,List.take_zero,DFA.evalFrom_cons,DFA.evalFrom_nil]; ac_rfl
  have headTest (s : List A) : (tables M s).1=suffix M s := by
    induction s with
    | nil => rfl
    | cons a s ih => funext y; exact congrFun ih (M.step y a)
  have pass (s : List A) (q : Q) (h : Q → Nat) :
      scan M (tables M s).2 (tables M s).1 q h=ledger M s q h := by
    induction s generalizing q h with
    | nil => rfl
    | cons a s ih =>
      change (∑ r : Q,if (tables M s).1 (M.step r a) then _ else 0)+_= _
      rw [ih,ledger,headTest]; rfl
  intro rows; rw [show scan M rows.2 rows.1 x (fun _ => 0)=_ from pass w x (fun _ => 0)]
  simpa [score,suffix,DFA.evalFrom_of_append] using gen w x (fun _ => 0)

end BurstScan
