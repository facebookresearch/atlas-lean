# Evaluation of a domain-translated function

Let $M$ have a scalar operation on $X$, let $Y$ be any set, and let $f:X\to Y$. For $c$ in the opposite copy of $M$ used to act on functions by precomposition, write $m$ for its underlying element of $M$. At any $x\in X$ the translated function has value $(c\cdot f)(x)=f(m\cdot x)$. No action on $Y$ is required.

## Idea

The action changes the argument, not the value after evaluation. For example, precomposing a function on the integers with $x\mapsto x+1$ makes its new value at zero equal its old value at one.

Source: Mathlib, [`DomMulAct.smul_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/DomAct/Basic.lean#L166 "DomMulAct.smul_apply").

## Statements

- [Evaluating a function after acting on its argument](shift-the-input.md)

## In Mathlib

- [Precomposition on equivariant maps for commuting scalar actions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/DomAct/ActionHom.lean#L42 "DomMulAct.smul_mulActionHom_apply")
