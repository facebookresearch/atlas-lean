/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Optimal fixed child orders for independent AND/OR evaluations -/

@[expose] public section
namespace ChildOrder

/-- **An AND/OR expression whose leaves have independent finite input samples.**
A leaf lists the outcomes of its single-bit query, once per sample. At a gate, form the
Cartesian product of the left and right sample spaces. True flags denote conjunction.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Definition 11.1, p. 211, Example 11.6, p. 212, and §11.3, Definition 11.15,
p. 216, <https://theory.cs.princeton.edu/complexity/book.pdf>. The text uses an AND/OR tree for query
complexity; this is a finite input model. -/
inductive Expr where | leaf (samples : List Bool) | gate (conj : Bool) (l r : Expr)

/-- **Count false and true inputs to a subtree, independent of evaluation order.**
For a conjunction only a pair of true outcomes passes; for a disjunction only a pair of
false outcomes fails. List multiplicity at a leaf supplies integer weights.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Definition 11.1, p. 211, Example 11.6, p. 212, and §11.3, Definition 11.15,
p. 216, <https://theory.cs.princeton.edu/complexity/book.pdf>. This gives the input counts for
averaging the cost of a query tree. -/
def counts : Expr → Nat × Nat
  | .leaf s => (s.count false,s.count true)
  | .gate c l r =>
    let (f,t) := counts l; let (g,u) := counts r
    if c then (f*(g+u)+t*g,t*u) else (f*g,t*(g+u)+f*u)

/-- **Compute total paid queries when the first subtree is evaluated before the second.**
The cost for the first is repeated once per right-hand sample. Only left samples with the
continuation outcome incur right cost: true for AND, false for OR. Costs count queries
summed over all input pairs, not just those pairs that reach the second child.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Definition 11.1, p. 211, Example 11.6, p. 212, and §11.3, Definition 11.15,
p. 216, <https://theory.cs.princeton.edu/complexity/book.pdf>. This is the short-circuit cost used for
the product input distribution. -/
def before (c : Bool) (l r : Nat × Nat) (x y : Nat) :=
  x*(r.1+r.2)+(if c then l.2 else l.1)*y

/-- **A feasible fixed depth-first evaluation chooses an order at every gate.**
A leaf has cost the length of its sample list. At a gate, either child may go first: the cost is
`before` applied to the two children's `counts` and costs, in the chosen order.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Definition 11.1, p. 211, Example 11.6, p. 212, and §11.3, Definition 11.15,
p. 216, <https://theory.cs.princeton.edu/complexity/book.pdf>. This defines the restricted class of
evaluation strategies compared here. -/
inductive Cost : Expr → Nat → Prop
  | leaf (s) : Cost (.leaf s) s.length
  | lr {c l r x y} : Cost l x → Cost r y → Cost (.gate c l r) (before c (counts l) (counts r) x y)
  | rl {c l r x y} : Cost l x → Cost r y → Cost (.gate c l r) (before c (counts r) (counts l) y x)

/-- **At each gate choose the cheaper of the two feasible orders.**
At each gate, take the smaller of the two `before` values, using the children's `best` values
as their costs. Nothing is divided by the number of inputs, so empty lists need no convention.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Definition 11.1, p. 211, Example 11.6, p. 212, and §11.3, Definition 11.15,
p. 216, <https://theory.cs.princeton.edu/complexity/book.pdf>. This recursive optimization is derived
here for the stated order policy. -/
def best : Expr → Nat
  | .leaf s => s.length
  | .gate c l r => min (before c (counts l) (counts r) (best l) (best r))
                       (before c (counts r) (counts l) (best r) (best l))

/-- **A one-gate work identity, and feasibility and minimality of `best`.**
For two lists $L$ and $R$ of (outcome, cost) samples, summing the left-first work $x+[b=c]\,y$
over all pairs from $L$ and $R$ gives `before` applied to the outcome counts and the cost sums
of the two lists. For any expression $e$, `best e` satisfies `Cost e (best e)`, and every $z$
with `Cost e z` has `best e ≤ z`. This does not optimize over general adaptive query
algorithms that might interleave the two subtrees.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Definition 11.1, p. 211, Example 11.6, p. 212, and §11.3, Definition 11.15,
p. 216, <https://theory.cs.princeton.edu/complexity/book.pdf>. The chapter defines the query-cost
model. The product accounting and optimization here concern independent samples and fixed
short-circuit orders. -/
theorem optimal (e : Expr) (c : Bool) (L R : List (Bool × Nat)) :
    ((L.flatMap (fun (b,x) => R.map (fun (_,y) => x+if b=c then y else 0))).sum) =
        before c ((L.filter (fun p => !p.1)).length,(L.filter (·.1)).length)
          ((R.filter (fun p => !p.1)).length,(R.filter (·.1)).length)
          ((L.map Prod.snd).sum) ((R.map Prod.snd).sum) ∧
    Cost e (best e) ∧ ∀ z, Cost e z → best e ≤ z := by
  have size (s : List (Bool × Nat)) :
      (s.filter (fun p => !p.1)).length+(s.filter (·.1)).length=s.length := by
    induction s with | nil => rfl | cons p s ih => rcases p with ⟨b,x⟩; cases b <;> simp <;> omega
  have row (b : Bool) (x : Nat) : (R.map (fun (_,y) => x+if b=c then y else 0)).sum=
      x*R.length+if b=c then (R.map Prod.snd).sum else 0 := by
    induction R with
    | nil => simp
    | cons p R ih => rcases p with ⟨d,y⟩; by_cases h : b=c <;> simp [h,Nat.mul_add] at * <;> omega
  constructor
  · induction L with
    | nil => simp [before]
    | cons p L ih =>
      rcases p with ⟨b,x⟩; cases b <;> cases c <;>
        simp [before,size,row,Nat.add_mul,Nat.mul_comm x R.length] at * <;> omega
  have mono (c) (l r : Nat × Nat) {x X y Y} (hx : x≤X) (hy : y≤Y) :
      before c l r x y ≤ before c l r X Y := by unfold before; gcongr
  constructor
  · induction e with
    | leaf s => exact .leaf s
    | gate c l r hl hr =>
      rw [best]; rcases min_choice (before c (counts l) (counts r) (best l) (best r))
        (before c (counts r) (counts l) (best r) (best l)) with h|h
      · rw [h]; exact .lr hl hr
      · rw [h]; exact .rl hl hr
  · intro z hz; induction hz with
    | leaf => rfl
    | lr _ _ il ir => exact (min_le_left ..).trans (mono _ _ _ il ir)
    | rl _ _ il ir => exact (min_le_right ..).trans (mono _ _ _ ir il)

end ChildOrder
