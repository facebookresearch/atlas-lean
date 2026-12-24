/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Nonuniform formulas for sparse Boolean slices -/

@[expose] public section
namespace SparseSlice

/-- **Binary-gate formula with polarized input leaves.**
A literal tests one input coordinate against a specified bit. Constants are allowed so
that the empty list of rows and the unique zero-variable assignment have definitions.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 6 exercises, Exercise 5, p. 113,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This formula model is used here to
implement the exercise's nonuniform construction. -/
inductive Form (n : Nat) where
  | const (b : Bool) | lit (i : Fin n) (b : Bool) | both (a b : Form n) | either (a b : Form n)
  deriving Repr

/-- **Truth value and syntax-tree node count.**
Every leaf contributes one and every binary gate contributes one in addition to the sizes
of its two subtrees. A negative literal is counted as one leaf, not as a shared input wire.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 6 exercises, Exercise 5, p. 113,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This joint interpretation makes the
size convention explicit. -/
def interpret {n : Nat} (x : Fin n → Bool) : Form n → Bool × Nat
  | .const b => (b,1)
  | .lit i b => (x i == b,1)
  | .both a b => let u := interpret x a; let v := interpret x b; (u.1 && v.1,1+u.2+v.2)
  | .either a b => let u := interpret x a; let v := interpret x b; (u.1 || v.1,1+u.2+v.2)

private def term {n : Nat} (row : Fin n → Bool) (is : List (Fin n)) :=
  is.foldr (fun i f => Form.both (.lit i (row i)) f) (.const true)

/-- **Compile one equality test per listed row and disjoin the results.**
A width-$n$ input is accepted when it agrees at all positions with some row. This builds a
formula from the supplied advice list; it does not find that list from a language decider.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 6 exercises, Exercise 5, p. 113,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This gives the nonuniform fixed-width
construction requested for sparse languages. -/
@[no_expose] def compile {n : Nat} (rows : List (Fin n → Bool)) : Form n :=
  rows.foldr (fun row f => .either (term row (List.finRange n)) f) (.const false)

private theorem measure {n : Nat} (row x : Fin n → Bool) (is : List (Fin n)) :
    ((interpret x (term row is)).1 = true ↔ ∀ i ∈ is, x i = row i) ∧
    (interpret x (term row is)).2 = 2*is.length+1 := by
  induction is with
  | nil => simp [term,interpret]
  | cons i is ih =>
    obtain ⟨b,k⟩ := ih
    change (((x i == row i) && (interpret x (term row is)).1) = true ↔ _) ∧
      1+1+(interpret x (term row is)).2 = _
    simp [b,k]; omega

/-- **Exact acceptance and formula size for a finite advice list.**
For every assignment $x$, the compiled formula returns true exactly if $x$ is listed.
With $m$ rows it uses $1+(2n+2)m$ nodes, counting even redundant duplicate rows. Taking
one row per accepted assignment avoids that duplication.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 6 exercises, Exercise 5, p. 113,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise asks for polynomial size.
This exact node count is for the stated basis. -/
theorem exact_size {n : Nat} (rows : List (Fin n → Bool)) (x : Fin n → Bool) :
    ((interpret x (compile rows)).1 = true ↔ x ∈ rows) ∧
    (interpret x (compile rows)).2 = 1+(2*n+2)*rows.length := by
  induction rows with
  | nil => simp [compile,interpret]
  | cons r rs ih =>
    obtain ⟨a,k⟩ := measure r x (List.finRange n)
    have eq : (interpret x (term r (List.finRange n))).1 = true ↔ x=r := by
      rw [a]; simp [funext_iff]
    change (((interpret x (term r (List.finRange n))).1 || (interpret x (compile rs)).1) = true ↔
      x ∈ r::rs) ∧ 1+(interpret x (term r (List.finRange n))).2+(interpret x (compile rs)).2 = _
    simp only [Bool.or_eq_true,eq,ih.1,List.mem_cons,k,List.length_finRange,ih.2,List.length_cons]
    constructor
    · trivial
    · ring

/-- **A polynomial bound on accepted rows gives a polynomial formula family.**
For each width let a supplied row list enumerate exactly the accepted assignments. If its
length is at most $c(n+1)^d$, the corresponding formulas have size at most
$(2c+1)(n+1)^{d+1}$. The lists and the formulas need not be uniformly computable.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 6 exercises, Exercise 5, p. 113,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the polynomial-size witness for
the exercise under the given representation. -/
theorem family (rows : (n : Nat) → List (Fin n → Bool)) (c d : Nat)
    (bound : ∀ n, (rows n).length ≤ c * (n + 1) ^ d) (n : Nat) (x : Fin n → Bool) :
    (interpret x (compile (rows n))).2 ≤ (2*c+1)*(n+1)^(d+1) := by
  rw [(exact_size _ _).2,pow_succ]; have le := Nat.mul_le_mul_left (2*n+2) (bound n)
  have pos : 0 < (n+1)^d := by positivity
  nlinarith [Nat.zero_le (n*(n+1)^d)]

end SparseSlice
