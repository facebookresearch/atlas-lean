# The polynomial ring over a Noetherian ring has dimension one more than the ring

Let $R$ be a commutative Noetherian ring with identity and let $R[X]$ be the polynomial ring in one variable over $R$. Then

$$
\dim R[X] = \dim R + 1 ,
$$

where $\dim$ is the Krull dimension, with values in $\{-\infty, 0, 1, 2, \dots\} \cup \{\infty\}$ and the conventions $-\infty + 1 = -\infty$ and $\infty + 1 = \infty$. No nonzero-ring hypothesis is required.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013, author-hosted at https://web.mit.edu/18.705/www/13Ed.pdf, Section 21 (Dimension). The polynomial-ring formula for a Noetherian ring is posed as an exercise in (21.18), p. 128; the exercise is repeated on p. 231 and solved on p. 232. The zero-ring convention is not specified there.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Polynomial.ringKrullDim_of_isNoetherianRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Polynomial.lean#L108 "Polynomial.ringKrullDim_of_isNoetherianRing").
