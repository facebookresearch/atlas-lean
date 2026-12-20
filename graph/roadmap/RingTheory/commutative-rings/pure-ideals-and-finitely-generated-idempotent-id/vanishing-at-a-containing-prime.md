# An elementwise multiplier test forces vanishing at a containing prime

Let $I$ be an ideal of a commutative ring $R$ with identity. Assume that for each $x\in I$ there is a $y\in I$ such that $xy=x$. If a prime ideal $P$ contains $I$, then the localization map $R\to R_P$ sends every element of $I$ to zero. Equivalently, $I$ lies in the kernel of that map.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 04PS](https://stacks.math.columbia.edu/tag/04PS), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, proof of Lemma 10.108.2, implication (5) to (7), at primes containing the ideal.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.le_ker_atPrime_of_forall_exists_eq_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Pure.lean#L99 "Ideal.le_ker_atPrime_of_forall_exists_eq_mul").
