/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Tree.Basic
import Mathlib.Tactic

/-! # Distance enumerators of ordered assignment pairs on read-once formulas -/

@[expose] public section
namespace PairShell
open Finset Polynomial

/-- **A formula occurrence is one independent Boolean input or a gate on two disjoint subtrees.**
The gate may compute any binary Boolean function. Reusing the same input coordinate at
different leaves is not part of this model. The formula is Mathlib's binary tree with the gate
stored at each internal node; `nil` is an input leaf.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuits, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines gate evaluation. -/
abbrev Tree := BinaryTree (Bool → Bool → Bool)

/-- **An input pair records both Boolean assignments, coordinate by coordinate.**
The first and second bits at each leaf belong to the first and second input respectively.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuits, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines Boolean inputs to
gates. Defined here. -/
abbrev Inputs : Tree → Type
  | .nil => Bool × Bool | .node _ l r => Inputs l × Inputs r

/-- **The finite inventory runs through all ordered pairs of independent leaf assignments.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuits, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies the Boolean input
setting. Defined here. -/
@[instance_reducible] def domain : (t : Tree) → Fintype (Inputs t)
  | .nil => inferInstanceAs (Fintype (Bool × Bool))
  | .node _ l r => letI := domain l; letI := domain r
                   inferInstanceAs (Fintype (Inputs l × Inputs r))

/-- **Evaluation returns both root verdicts and the number of differing leaf coordinates.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuits, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text defines gate evaluation.
Defined here. -/
def measure : (t : Tree) → Inputs t → (Bool × Bool) × Nat
  | .nil,(a,b) => ((a,b),if a=b then 0 else 1)
  | .node op l r,(x,y) =>
    let a := measure l x; let b := measure r y
    ((op a.1.1 b.1.1,op a.1.2 b.1.2),a.2+b.2)

/-- **The joint entry enumerates both output bits by the Hamming distance of the two inputs.**
Each allowed left/right verdict combination contributes the product of its two entries.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuits, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives gate truth functions.
Defined here. -/
noncomputable def entry : Tree → (Bool × Bool) → ℕ[X]
  | .nil,z => if z.1=z.2 then 1 else X
  | .node op l r,z => ∑ a : Bool × Bool,∑ b : Bool × Bool,
      if (op a.1 b.1,op a.2 b.2)=z then entry l a*entry r b else 0

/-- **Leaf count is the number of independently assigned input coordinates.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuits, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies the formula
setting. -/
abbrev leaves : Tree → Nat := BinaryTree.numLeaves

/-- **Each coefficient counts ordered input pairs with prescribed verdicts and distance.**
The exponent is the distance, not a count of changed internal gates. Summing over the four
root verdict pairs gives $(2+2X)^n$ for $n$ leaf occurrences, regardless of the gates.
In particular off-diagonal entries count ordered pairs with different outputs.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuits, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies Boolean formula
evaluation. Proved here. -/
theorem census (t : Tree) :
    let _inst := domain t
    (∀ z k,(entry t z).coeff k=(univ.filter (fun x : Inputs t => measure t x=(z,k))).card) ∧
    (∑ z,entry t z)=(2+2*X)^leaves t := by
  classical
  intro _
  let inst (t : Tree) := domain t
  have group (u : Tree) (f : (Bool × Bool) → ℕ[X]) :
      (∑ a,(∑ x : Inputs u,if (measure u x).1=a then X^(measure u x).2 else 0)*f a)=
        ∑ x : Inputs u,X^(measure u x).2*f (measure u x).1 := by
    simp only [sum_mul,ite_mul,zero_mul]; rw [sum_comm]; simp
  have expansion (u : Tree) (z : Bool × Bool) : entry u z=
      ∑ x : Inputs u,if (measure u x).1=z then X^(measure u x).2 else 0 := by
    induction u generalizing z with
    | nil => obtain ⟨a,b⟩ := z; cases a <;> cases b <;> simp [entry,measure]
    | node op l r il ir =>
      let G (a b : Bool × Bool) := (op a.1 b.1,op a.2 b.2)
      let test (a b : Bool × Bool) : ℕ[X] := if G a b=z then 1 else 0
      have re (a : Bool × Bool) : (∑ b,if G a b=z then entry l a*entry r b else 0)=
          entry l a*(∑ y : Inputs r,X^(measure r y).2*test a (measure r y).1) := by
        rw [←group r (test a),mul_sum]; apply sum_congr rfl; intro b _
        rw [←ir]; by_cases h : G a b=z <;> simp [test,h]
      change (∑ a : Bool × Bool,∑ b : Bool × Bool,if G a b=z then _ else 0)=_
      simp_rw [re,il]
      rw [group l (fun a => ∑ y : Inputs r,X^(measure r y).2*test a (measure r y).1)]
      change _=∑ x : Inputs l × Inputs r,_; rw [Fintype.sum_prod_type]
      apply sum_congr rfl; intro x _; rw [mul_sum]; apply sum_congr rfl; intro y _
      change _=if G (measure l x).1 (measure r y).1=z then
        X^((measure l x).2+(measure r y).2) else 0
      by_cases h : G (measure l x).1 (measure r y).1=z <;> simp [test,h,pow_add]
  constructor
  · intro z k; rw [expansion,finsetSum_coeff]; simp only [apply_ite (fun p : ℕ[X] => p.coeff k),
      coeff_X_pow,coeff_zero,←ite_and,sum_boole,Nat.cast_id]; congr 1; ext x
    simp [Prod.ext_iff,eq_comm]
  · induction t with
    | nil => simp [entry,Fintype.sum_prod_type,leaves,BinaryTree.numLeaves]; ring
    | node op l r il ir =>
      simp only [entry]; rw [sum_comm]
      apply Eq.trans _ (pow_add (2+2*X) (leaves l) (leaves r)).symm
      rw [←il,←ir,sum_mul]; apply sum_congr rfl; intro a _; rw [sum_comm,mul_sum]; simp

/-- **At distance $k$ the verdict classes give one binomial shell per first input.**
Each of the two verdict bits is ordered. Shells beyond the number of leaves have size zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuits, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies Boolean formula
inputs. Proved here. -/
theorem shell (t : Tree) (k : Nat) :
    (∑ z,(entry t z).coeff k)=2^(leaves t)*(leaves t).choose k := by
  have h := congrArg (fun p : ℕ[X] => p.coeff k) (census t).2
  have e : (2+2*X : ℕ[X])=C 2*(1+X) := by simp; ring
  simpa only [finsetSum_coeff,e,mul_pow,←C_pow,coeff_C_mul,coeff_one_add_X_pow,Nat.cast_id] using h

end PairShell
