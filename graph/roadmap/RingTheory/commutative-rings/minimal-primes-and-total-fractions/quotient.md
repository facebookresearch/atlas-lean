# Reading minimal primes over an ideal in the quotient ring

Let $I$ be an ideal in a commutative ring $R$ with identity and let
$\pi:R\to R/I$ be the quotient map. The primes of $R$ minimal among those containing
$I$ are exactly the inverse images under $\pi$ of the minimal primes of $R/I$:

$$
\operatorname{Min}_R(I)=\{\pi^{-1}(\mathfrak q):\mathfrak q\in\operatorname{Min}(R/I)\}.
$$

Here a minimal prime of a ring is a prime minimal over zero. When $I=R$, both sets
are empty.

## Sources

- The Stacks Project Authors, [Tag 00E5](https://stacks.math.columbia.edu/tag/00E5), the correspondence for primes containing an ideal with the primes in the quotient; [pinned source](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L3227-L3244).
- Pinned formal statement: [Ideal.minimalPrimes_eq_comap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/MinimalPrime/Localization.lean#L166 "Ideal.minimalPrimes_eq_comap").
