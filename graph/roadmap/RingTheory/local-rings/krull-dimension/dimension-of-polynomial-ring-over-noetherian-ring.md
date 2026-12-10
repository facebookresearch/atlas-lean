# The polynomial ring over a Noetherian ring has dimension one more than the ring

Let $R$ be a commutative Noetherian ring with identity and let $R[X]$ be the polynomial ring in one variable over $R$. Then

$$
\dim R[X] = \dim R + 1 ,
$$

where $\dim$ is the Krull dimension, with values in $\{-\infty, 0, 1, 2, \dots\} \cup \{\infty\}$ and the conventions $-\infty + 1 = -\infty$ and $\infty + 1 = \infty$. The zero ring is included: then $R[X]$ is also zero and both sides are $-\infty$.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013, author-hosted at https://web.mit.edu/18.705/www/13Ed.pdf, Section 21 (Dimension), Exercise (21.18), with its solution in the book's solutions to the exercises.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Polynomial.ringKrullDim_of_isNoetherianRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Polynomial.lean#L108 "Polynomial.ringKrullDim_of_isNoetherianRing").
