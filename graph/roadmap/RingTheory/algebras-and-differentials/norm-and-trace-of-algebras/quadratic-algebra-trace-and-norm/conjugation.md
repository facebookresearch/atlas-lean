# Conjugation in a quadratic algebra

Let $R$ be a commutative ring with identity, let $a,b\in R$, and write $S=R\oplus R\omega$ for the $R$-algebra with $\omega^2=a+b\omega$. The conjugation automorphism of the $R$-algebra $S$ fixes the scalars and takes $\omega$ to $b-\omega$. In the chosen coordinates its action is

$$
\overline{x+y\omega}=(x+by)-y\omega.
$$

## Sources

- John Voight, [*Discriminants and the monoid of quadratic rings*](https://jvoight.github.io/articles/monoid-011721.pdf), author’s version dated 17 January 2021, p. 2 and §3, p. 14, following Definition 3.1, on the standard involution; the relation there is written with coefficients $t=b$ and $n=-a$.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [QuadraticAlgebra.starAlgEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/QuadraticAlgebra/Basic.lean#L249 "QuadraticAlgebra.starAlgEquiv").
