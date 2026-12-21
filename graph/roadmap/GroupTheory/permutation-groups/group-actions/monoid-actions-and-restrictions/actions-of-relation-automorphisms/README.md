# Actions of relation automorphisms

Let $R$ be a binary relation on a set $X$. Its automorphisms are the bijections $f:X\to X$ such that $R(f(x),f(y))$ holds exactly when $R(x,y)$ does. Their group, with composition as product and the identity function as unit, acts on $X$ by $f\cdot x=f(x)$.

## Idea

The flag example shows the same action at two levels: apply an order automorphism to the points of a maximal chain to obtain the points of the transported chain.

Sources:

- Mathlib, [`RelIso.applyMulAction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Action/End.lean#L56 "RelIso.applyMulAction").
- Mathlib, [`Flag.coe_smul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Action/Flag.lean#L33 "Flag.coe_smul").

## Statements

- [Evaluation action of the automorphism group of a relation](evaluation.md)
- [Underlying set of the image of an order flag](maps-on-flags.md) — for an order relation, this describes how the action on individual points transports an entire maximal chain.

## In Mathlib

- [Evaluating a product of relation automorphisms](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/End.lean#L89 "RelIso.mul_apply")
