/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Optimal depth-first child order on an expression stack -/

@[expose] public section
namespace ExprStack

/-- **An expression tree with an execution-order bit at each binary operator.**
The bit does not change the semantic left and right operands. True requests evaluation
of the right child before the left. Leaves carry literal values in an arbitrary type.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.4, arithmetic-expression grammar, p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture uses
binary arithmetic expression trees; the order annotation is local. -/
inductive Expr (A : Type*) where | lit (a : A) | bin (rightFirst : Bool) (l r : Expr A)

/-- **Interpret a binary expression without regard to its annotated execution order.**
The supplied binary operation need not be commutative or associative.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.4, arithmetic-expression grammar, p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This gives
operand-sensitive semantics for the evaluation-order question. -/
def value {A : Type*} (op : A → A → A) : Expr A → A
  | .lit a => a | .bin _ l r => op (value op l) (value op r)

/-- **Emit postfix code using a reverse-operand combine after evaluating the right child first.**
Left-injected instructions push literals. A right-injected Boolean combines two stack
entries with the chosen operand convention. The stack top is its list head.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.4, arithmetic-expression grammar, p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This compiles a
single-operation abstraction inspired by that grammar (one binary operation throughout, the bit
selecting only the order), not the cited grammar itself. -/
def code {A : Type*} : Expr A → List (A ⊕ Bool)
  | .lit a => [.inl a]
  | .bin b l r => (if b then code r++code l else code l++code r)++[.inr b]

/-- **Execute postfix instructions, recording the stack height after each push.**
A push puts the literal on top of the stack and replaces the recorded value by its maximum
with the new height; a combine pops two entries, pushes their combination and leaves the
recorded value unchanged. A combine with fewer than two entries aborts the run (`none`).
The caller supplies the initial stack and a prior value `p`. On success the result records the
maximum of `p` and the heights immediately after pushes. If `p` equals the initial height,
this is the actual peak including the starting stack. For `code t` the recorded value is
`max p (initial height + need t)`.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.4, arithmetic-expression grammar, p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This interpreter
gives a concrete meaning to the claimed operand-storage bound. -/
def run {A : Type*} (op : A → A → A) : List (A ⊕ Bool) → List A × Nat → Option (List A × Nat)
  | [],z => some z
  | .inl a::w,(s,p) => run op w (a::s,max p (s.length+1))
  | .inr b::w,(y::x::s,p) => run op w ((if b then op y x else op x y)::s,p)
  | .inr _::_,_ => none

/-- **Additional operand capacity required by this particular depth-first order.**
The first child's result remains on the stack while the second child runs, costing one
extra slot during that second evaluation.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.4, arithmetic-expression grammar, p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This measures the
storage of the postfix program, not its instruction count. -/
def need {A : Type*} : Expr A → Nat
  | .lit _ => 1
  | .bin b l r => if b then max (need r) (need l+1) else max (need l) (need r+1)

/-- **Choose child orders bottom up, evaluating the more demanding child first.**
Ties choose the left first. This changes only order bits, never the syntax-tree operands.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.4, arithmetic-expression grammar, p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The order
optimization is constructed here for depth-first arithmetic evaluation. -/
def arrange {A : Type*} : Expr A → Expr A
  | .lit a => .lit a
  | .bin _ l r => let x := arrange l; let y := arrange r; .bin (decide (need x<need y)) x y

/-- **The arranged tree attains the least depth-first peak and preserves the computed value.**
On any existing operand stack, the compiled program adds just its value, leaving the old
entries intact. The observed peak is the greater of the prior peak and the original height
plus its annotated requirement. Rearranging cannot increase that requirement for any given
annotation. At an internal node the optimum is the larger child optimum if they differ,
or one more when they coincide. This does not compare machines with arbitrary spilling.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.4, arithmetic-expression grammar, p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the expression setting. The compiler, exact stack trace bound and order comparison here refer
to the stated postfix model. -/
theorem peak {A : Type*} (op : A → A → A) (t : Expr A) :
    (∀ s p, run op (code t) (s,p)=some (value op t::s,max p (s.length+need t))) ∧
    value op (arrange t)=value op t ∧ need (arrange t) ≤ need t ∧
    (∀ b (l r : Expr A), need (arrange (.bin b l r))=
      max (need (arrange l)) (need (arrange r)) +
        if need (arrange l)=need (arrange r) then 1 else 0) := by
  have cat (u v : List (A ⊕ Bool)) (z) : run op (u++v) z=(run op u z).bind (run op v) := by
    induction u generalizing z with
    | nil => rfl
    | cons i u ih => cases i with
      | inl a => exact ih _
      | inr b => rcases z with ⟨_ | ⟨y,_ | ⟨x,s⟩⟩,p⟩ <;> first | rfl | exact ih _
  have laws (e : Expr A) : (∀ s p, run op (code e) (s,p)=
      some (value op e::s,max p (s.length+need e))) ∧ value op (arrange e)=value op e ∧
      need (arrange e) ≤ need e := by
    induction e with
    | lit a => simp [code,run,need,arrange,value]
    | bin b l r il ir =>
      obtain ⟨el,vl,hl⟩ := il; obtain ⟨er,vr,hr⟩ := ir
      refine ⟨?_,by simp [arrange,value,vl,vr],?_⟩
      · intro s p; cases b <;> simp [code,cat,el,er,run,value,need] <;> omega
      · cases b <;> simp [arrange,need] <;> split <;> omega
  obtain ⟨e,v,h⟩ := laws t; refine ⟨e,v,h,?_⟩; intro b l r
  simp [arrange,need]; split_ifs <;> omega

end ExprStack
