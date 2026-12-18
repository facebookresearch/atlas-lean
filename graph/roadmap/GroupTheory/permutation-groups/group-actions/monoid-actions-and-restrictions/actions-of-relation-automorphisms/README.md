# Actions of relation automorphisms

Let $R$ be a binary relation on a set $X$. Its automorphisms are the bijections $f:X\to X$ such that $R(f(x),f(y))$ holds exactly when $R(x,y)$ does. Their group under composition acts on $X$ by $f\cdot x=f(x)$.

## Idea

An automorphism acts on a point by evaluating its underlying bijection at that point.

Source: Mathlib, [`RelIso.applyMulAction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Action/End.lean#L56 "RelIso.applyMulAction").

## Statements

- [Evaluation action of the automorphism group of a relation](evaluation.md)
- [Underlying set of the image of an order flag](maps-on-flags.md)

## In Mathlib

- [Evaluating a product of relation automorphisms](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/End.lean#L89 "RelIso.mul_apply")
