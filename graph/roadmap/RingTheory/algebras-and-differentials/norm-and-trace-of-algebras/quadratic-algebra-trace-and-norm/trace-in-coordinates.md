# The trace in quadratic coordinates

Let $R$ be a commutative ring with identity, let $a,b\in R$, and write $S=R\oplus R\omega$ for the $R$-algebra with $\omega^2=a+b\omega$. The trace is the $R$-linear map $S\to R$ whose value on $x+y\omega$ is $2x+by$.

## Sources

- John Voight, [*Discriminants and the monoid of quadratic rings*](https://jvoight.github.io/articles/monoid-011721.pdf), author’s version dated 17 January 2021, §3, p. 14, after Definition 3.1, for linearity of the trace in a quadratic algebra.
- John Voight, [*Quaternion Algebras*](https://jvoight.github.io/quat-book.pdf), v1.0.7u (5 August 2026), Chapter 3, Exercise 2, p. 43, gives the coordinate expression over a field with generator relation $\omega^2=t\omega-n$; the pinned map permits any commutative base ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [QuadraticAlgebra.trace](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/QuadraticAlgebra/Basic.lean#L395 "QuadraticAlgebra.trace").
