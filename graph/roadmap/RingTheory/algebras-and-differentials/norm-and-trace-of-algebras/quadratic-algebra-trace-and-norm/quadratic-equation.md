# Every element satisfies the quadratic trace–norm equation

Let $R$ be a commutative ring with identity, let $a,b\in R$, and write $S=R\oplus R\omega$ for the $R$-algebra with $\omega^2=a+b\omega$. For every $z\in S$, with trace $\operatorname{Tr}(z)\in R$, norm $N(z)\in R$ and scalar inclusion $\iota:R\to S$, the following identity holds in $S$:

$$
z^2-\operatorname{Tr}(z)\,z+\iota(N(z))=0.
$$

The middle product denotes scalar multiplication by the trace.

## Sources

- John Voight, [*Discriminants and the monoid of quadratic rings*](https://jvoight.github.io/articles/monoid-011721.pdf), author’s version dated 17 January 2021, §3, p. 14, after Definition 3.1, for the quadratic identity of an element of a quadratic algebra.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [QuadraticAlgebra.sq_sub_trace_smul_add_norm_eq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/QuadraticAlgebra/Basic.lean#L440 "QuadraticAlgebra.sq_sub_trace_smul_add_norm_eq_zero").
