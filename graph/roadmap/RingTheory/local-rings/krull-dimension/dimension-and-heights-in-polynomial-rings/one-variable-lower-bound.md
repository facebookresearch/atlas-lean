# A lower bound for dimension after adjoining one variable

Let $R$ be a commutative ring with identity. Its polynomial ring in one indeterminate satisfies

$$\dim R+1\ \leq\ \dim R[X].$$

Here $\dim$ is Krull dimension. For the zero ring the empty prime spectrum has dimension $-\infty$, with $-\infty+1=-\infty$; for infinite dimension, $+\infty+1=+\infty$. There is no Noetherian hypothesis.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (15.19), p. 92, lower bound and the prime-chain argument in the solution, p. 216. The extended dimension convention here is that of the pinned statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [ringKrullDim_succ_le_ringKrullDim_polynomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/NonZeroDivisors.lean#L68 "ringKrullDim_succ_le_ringKrullDim_polynomial").
