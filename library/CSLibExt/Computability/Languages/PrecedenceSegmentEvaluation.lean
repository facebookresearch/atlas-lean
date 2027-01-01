/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic

/-! # Precedence evaluation by composable segment summaries -/

@[expose] public section
namespace PrecedenceScan

/-- **Record an operand together with its preceding infix operator.**
The expression starts with a separate initial operand. Each subsequent token either
extends the current product on the right or starts a new summand. There are no nullary
operators, implicit operands or parentheses in this fragment.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.4, arithmetic-expression grammar, p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This encodes the
flat fragment of the arithmetic grammar from the lecture. -/
inductive Tok (R : Type*) where | plus (x : R) | times (x : R)

/-- **A segment either only scales the open term or also starts new terms.**
For a noncommutative semiring, a segment with a plus sign has a first multiplier, a sum
of completed internal terms and a final open product. Operand order matters in each product.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.4, arithmetic-expression grammar, p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. These summaries
implement the precedence distinction in the grammar. -/
inductive Seg (R : Type*) where | scale (m : R) | split (first middle last : R)

/-- **Act on a completed sum and an open product.**
A pure multiplication segment extends only the open product. A segment with addition
transfers the old product with its multiplier to the sum and leaves a new open product.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.4, arithmetic-expression grammar, p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the
two-register interpretation of the segment summary. -/
def act {R : Type*} [Semiring R] (s : Seg R) (a p : R) : R × R :=
  match s with | .scale x => (a,p*x) | .split x y z => (a+p*x+y,z)

/-- **Compose adjacent segment summaries in left-to-right token order.**
The middle contribution at a join of split segments includes the left segment's open
product multiplied on the right by the first factor of the right segment.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.4, arithmetic-expression grammar, p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the
composition rule for the flat arithmetic fragment. -/
def join {R : Type*} [Semiring R] : Seg R → Seg R → Seg R
  | .scale x,.scale y => .scale (x*y)
  | .scale x,.split u v w => .split (x*u) v w
  | .split x y z,.scale u => .split x y (z*u)
  | .split x y z,.split u v w => .split x (y+z*u+v) w

/-- **Summarize any list of infix tokens without knowing the initial operand.**
A plus token finishes the pending term with multiplier one; a times token keeps the sum
unchanged. The empty segment acts as the identity.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.4, arithmetic-expression grammar, p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This assembles the
segment actions of the evaluation routine. -/
def summary {R : Type*} [Semiring R] : List (Tok R) → Seg R
  | [] => .scale 1
  | .plus x::ws => join (.split 1 0 x) (summary ws)
  | .times x::ws => join (.scale x) (summary ws)

/-- **Evaluate one maximal multiplication run at a time, separating runs at plus signs.**
The first argument is the product accumulated in the current run. On seeing plus, add
that complete product to the value of the remaining runs, starting from the new operand.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.4, arithmetic-expression grammar, p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the
arithmetic meaning of the unparenthesized expression grammar. -/
def value {R : Type*} [Semiring R] (p : R) : List (Tok R) → R
  | [] => p | .plus x::ws => p+value x ws | .times x::ws => value (p*x) ws

/-- **Summaries compose across arbitrary cuts and compute the sum of the product runs.**
For any two consecutive token segments over a semiring, evaluating their concatenation
has precisely the register effect of the two summaries in succession. Summing the two
final registers gives the initial completed sum plus the expression's precedence value.
No commutativity of multiplication is needed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.4, arithmetic-expression grammar, p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the precedence grammar. The segment equations and arbitrary-cut invariant are proved here for
the fragment without parentheses. -/
theorem evaluation {R : Type*} [Semiring R] (u v : List (Tok R)) (a p : R) :
    act (summary (u++v)) a p = Function.uncurry (act (summary v)) (act (summary u) a p) ∧
    (act (summary u) a p).1+(act (summary u) a p).2 = a+value p u := by
  have compose (s t : Seg R) (a p : R) : act (join s t) a p =
      Function.uncurry (act t) (act s a p) := by
    cases s <;> cases t <;> simp [act,join,Function.uncurry,add_assoc,mul_assoc]
  have plusAct (w : List (Tok R)) (x a p : R) :
      act (summary (.plus x::w)) a p = act (summary w) (a+p) x := by
    rw [summary,compose]; simp [Function.uncurry,act]
  have timesAct (w : List (Tok R)) (x a p : R) :
      act (summary (.times x::w)) a p = act (summary w) a (p*x) := by
    rw [summary,compose]; rfl
  induction u generalizing a p with
  | nil => simp [act,summary,value,Function.uncurry]
  | cons t u ih =>
    cases t with
    | plus x => simpa only [List.cons_append,plusAct,value,add_assoc] using ih (a+p) x
    | times x => simpa only [List.cons_append,timesAct,value] using ih a (p*x)

end PrecedenceScan
