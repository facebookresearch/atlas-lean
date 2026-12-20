# The norm is the product of the two conjugates

Let $R$ be a commutative ring with identity, let $a,b\in R$, and write $S=R\oplus R\omega$ for the $R$-algebra with $\omega^2=a+b\omega$. For $z=x+y\omega$, let $N(z)=x^2+bxy-ay^2$ in $R$ and let $\bar z=(x+by)-y\omega$ be its conjugate in $S$. Writing $\iota:R\to S$ for the scalar inclusion, one has

$$
\iota(N(z))=z\bar z.
$$

## Sources

- John Voight, [*Discriminants and the monoid of quadratic rings*](https://jvoight.github.io/articles/monoid-011721.pdf), author’s version dated 17 January 2021, §3, p. 14, paragraph after Definition 3.1, which identifies the conjugate product with the norm in the scalar subring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [QuadraticAlgebra.algebraMap_norm_eq_mul_star](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/QuadraticAlgebra/Basic.lean#L299 "QuadraticAlgebra.algebraMap_norm_eq_mul_star").
