# The trace is the sum of the two conjugates

Let $R$ be a commutative ring with identity, let $a,b\in R$, and write $S=R\oplus R\omega$ for the $R$-algebra with $\omega^2=a+b\omega$. Write $\iota:R\to S$ for the scalar inclusion and $z\mapsto\bar z$ for conjugation. For every $z\in S$,

$$
\iota(\operatorname{Tr}(z))=z+\bar z.
$$

Here $\operatorname{Tr}(x+y\omega)=2x+by$.

## Sources

- John Voight, [*Discriminants and the monoid of quadratic rings*](https://jvoight.github.io/articles/monoid-011721.pdf), author’s version dated 17 January 2021, §3, p. 14, paragraph after Definition 3.1, for the sum defining the trace in the scalar subring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [QuadraticAlgebra.algebraMap_trace_eq_add_star](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/QuadraticAlgebra/Basic.lean#L430 "QuadraticAlgebra.algebraMap_trace_eq_add_star").
