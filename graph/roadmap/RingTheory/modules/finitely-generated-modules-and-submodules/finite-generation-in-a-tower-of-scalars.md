# Finite generation in a tower of scalars

Let $R$ and $A$ be semirings, with $A$ a left $R$-module. Let $M$ be a commutative monoid under addition with left module structures over both $R$ and $A$. Suppose that the scalar actions are compatible:

$$
(r\cdot a)\cdot x=r\cdot(a\cdot x)
\quad\text{for all }r\in R,\ a\in A,\ x\in M.
$$

If $A$ is finitely generated as an $R$-module and $M$ is finitely generated as an $A$-module, then $M$ is finitely generated as an $R$-module.

Finite generation means that a finite set spans the module over the indicated semiring. The empty set is allowed as a generating set for the zero module. Neither semiring is required to be commutative.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Module.Finite.trans`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Finiteness/Basic.lean#L365-L372 "Module.Finite.trans").
