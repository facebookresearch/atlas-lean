# Truth of an existential formula

Let $L$ be a first-order language and $M$ an $L$-structure. Fix a set $A$ of free variables, an assignment $v:A\to M$, a natural number $n$ and a tuple $s:\operatorname{Fin} n\to M$ of values for the bound variables already in scope. Let $\theta$ be an $L$-formula with free variables in $A$ and $n+1$ bound variables in scope, indexed from $0$ to $n$.

Write $\exists x_n\,\theta$ for the formula that binds the last variable. In classical first-order semantics, $M\models_{v,s}\exists x_n\,\theta$ if and only if there is an $a\in M$ with $M\models_{v,s^a}\theta$. The extended tuple satisfies $s^a(i)=s(i)$ for $i<n$ and $s^a(n)=a$. For $n=0$ the original tuple is empty.

## Sources

Mathlib, [`FirstOrder.Language.BoundedFormula.realize_ex`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Semantics.lean#L339-L341 "FirstOrder.Language.BoundedFormula.realize_ex"), with the [variable assignments](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Semantics.lean#L245-L255 "FirstOrder.Language.BoundedFormula.Realize") and the [existential binder](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Syntax.lean#L381-L384 "FirstOrder.Language.BoundedFormula.ex").
