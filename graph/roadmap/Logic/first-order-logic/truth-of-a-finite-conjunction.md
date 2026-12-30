# Truth of a finite conjunction of first-order formulas

Let $L$ be a first-order language with equality and $M$ an $L$-structure. No nonemptiness assumption is imposed on $M$. Let $A$ index the free variables and let $n$ be a natural number. Consider a finite list $F$ of $L$-formulas whose free variables come from $A$, with $n$ bound variables already in scope. Fix assignments $v:A\to M$ and $b:\{0,\ldots,n-1\}\to M$ for the free and in-scope bound variables, respectively. The index set for $b$ is empty when $n=0$.

Write $C(F)$ for the conjunction formed from the right, with $C([])=\top$ and $C(\varphi::F)=\varphi\land C(F)$, where $\varphi::F$ puts $\varphi$ at the front of $F$. Here $\top$ denotes truth. Write $M\models_{v,b}\varphi$ when $\varphi$ is true under these assignments. Then

$$
M\models_{v,b} C(F)\quad\Longleftrightarrow\quad
\text{for every }\varphi\in F,\quad M\models_{v,b}\varphi.
$$

## Sources

Mathlib, [`FirstOrder.Language.BoundedFormula.realize_foldr_inf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Semantics.lean#L278-L282 "FirstOrder.Language.BoundedFormula.realize_foldr_inf"), with [the structure assumptions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Semantics.lean#L54-L60), [the variable convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Syntax.lean#L307-L321), [truth and conjunction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Syntax.lean#L386-L390) and [evaluation of formulas](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Semantics.lean#L245-L252).
