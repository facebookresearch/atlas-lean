# Subalgebras over a commutative semiring

Let $R$ be a commutative semiring with identity and $A$ a semiring with identity, not necessarily commutative. Suppose $A$ is an $R$-algebra with structure map $\iota:R\to A$: this is a unital semiring homomorphism whose image lies in the centre of $A$, with scalar action $r\cdot a=\iota(r)a$.

An **$R$-subalgebra** of $A$ is a subset of $A$ containing $0$, $1$ and every $\iota(r)$ for $r\in R$, and closed under addition and multiplication. The map $\iota$ need not be injective.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Subalgebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Subalgebra/Basic.lean#L29 "Subalgebra"), with the convention for [Algebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Defs.lean#L94 "Algebra").
