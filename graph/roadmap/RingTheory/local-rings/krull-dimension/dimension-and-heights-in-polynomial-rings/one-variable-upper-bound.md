# An upper bound for dimension after adjoining one variable

For every commutative ring $R$ with identity, the Krull dimension of its polynomial ring in one indeterminate satisfies

$$\dim R[X]\ \leq\ 2\dim R+1.$$

The bound is weak, not strict. It does not require $R$ to be Noetherian or to have finite dimension. The right side is $-\infty$ if $R$ is the zero ring and $+\infty$ if $\dim R=+\infty$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (15.19), p. 92, upper bound, and its solution, p. 216, counting primes in a chain with the same contraction. The pinned dimension takes the value $-\infty$ for the empty spectrum.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.ringKrullDim_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Polynomial.lean#L32 "Polynomial.ringKrullDim_le").
