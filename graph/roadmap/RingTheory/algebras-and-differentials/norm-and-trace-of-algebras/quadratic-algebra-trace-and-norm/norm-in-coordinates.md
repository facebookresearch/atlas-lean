# The norm form of a quadratic algebra

Let $R$ be a commutative ring with identity, let $a,b\in R$, and write $S=R\oplus R\omega$ for the $R$-algebra with $\omega^2=a+b\omega$. The norm is the multiplicative map $N:S\to R$, preserving $1$, given by

$$
N(x+y\omega)=x^2+bxy-ay^2.
$$

## Sources

- John Voight, [*Discriminants and the monoid of quadratic rings*](https://jvoight.github.io/articles/monoid-011721.pdf), author’s version dated 17 January 2021, §3, p. 14, after Definition 3.1, for multiplicativity of the norm.
- John Voight, [*Quaternion Algebras*](https://jvoight.github.io/quat-book.pdf), v1.0.7u (5 August 2026), Chapter 3, Exercise 2, p. 43, for the quadratic form over a field; its constant parameter $n$ equals $-a$ here. The declaration holds over a commutative ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [QuadraticAlgebra.norm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/QuadraticAlgebra/Basic.lean#L266 "QuadraticAlgebra.norm").
