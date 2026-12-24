/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Verifying a guessed read/write log by cell projections -/

@[expose] public section
namespace CellAudit

/-- **Replay an addressed log on an actual initial tape.**
An event gives an address, guessed old symbol and replacement symbol. A wrong guess
invalidates the log immediately; otherwise only the addressed cell changes. The tape is
just its content function: head motion and control are not certified by this test.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 2, Exercise 1 and its hint, pp. 61–62,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This formalizes the data-consistency
part of checking guessed tape accesses. -/
def play {A V : Type*} [DecidableEq A] [DecidableEq V] :
    List (A × V × V) → (A → V) → Option (A → V)
  | [],t => some t
  | (a,r,v)::s,t => if t a=r then play s (Function.update t a v) else none

/-- **Extract the guessed read/write pairs for one address in their original order.**
No events at distinct addresses are compared or commuted within this ordered subsequence.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 2, Exercise 1 and its hint, pp. 61–62,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Checking a projected list isolates the
consistency obligation for one cell. -/
def project {A V : Type*} [DecidableEq A] (a : A) : List (A × V × V) → List (V × V)
  | [] => [] | (b,r,v)::s => if b=a then (r,v)::project a s else project a s

/-- **Check a one-cell sequence and return its ending symbol.**
The initial read must match the initial symbol, and every subsequent read sees the last
write. With no accesses the initial symbol is also the final symbol.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 2, Exercise 1 and its hint, pp. 61–62,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the single-address verifier
used for the guessed tape content. -/
def check {V : Type*} [DecidableEq V] : List (V × V) → V → Option V
  | [],x => some x | (r,v)::s,x => if x=r then check s v else none

/-- **The complete replay result is determined exactly by the ordered lists at each address.**
For any proposed final tape, global replay returns it if and only if every one-cell check
returns its corresponding symbol. Thus preserving the per-address subsequences preserves
failure as well as the final tape on success, for every starting tape.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 2, Exercise 1 and its hint, pp. 61–62,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The hint checks consistency after
guessing a machine run. This is a cellwise criterion on recorded reads and writes rather than
the full machine simulation. -/
theorem localize {A V : Type*} [DecidableEq A] [DecidableEq V] (s u : List (A × V × V))
    (t f : A → V) :
    (play s t=some f ↔ ∀ a, check (project a s) (t a)=some (f a)) ∧
    ((∀ a, project a s=project a u) → play s t=play u t) := by
  have spec (w : List (A × V × V)) (v f : A → V) :
      play w v=some f ↔ ∀ a, check (project a w) (v a)=some (f a) := by
    induction w generalizing v with
    | nil => simp [play,project,check,funext_iff]
    | cons p w ih =>
      rcases p with ⟨b,r,y⟩; by_cases e : v b=r
      · simp only [play,ite_eq_left e,ih]; apply forall_congr'; intro a
        by_cases j : b=a
        · subst a; simp [project,check,e]
        · simp [project,j,Function.update_of_ne (Ne.symm j)]
      · simp only [play,ite_eq_right e,reduceCtorEq,false_iff]; intro h
        simpa [project,check,e] using h b
  refine ⟨spec s t f,?_⟩; intro same
  have eq (g : A → V) : play s t=some g ↔ play u t=some g := by
    simp only [spec,same]
  cases h : play s t <;> cases j : play u t <;> simp_all

end CellAudit
