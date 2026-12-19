# Going down for integral extensions of a normal domain

Let $R \subseteq S$ be an inclusion of integral domains, with $R$ a subring of $S$ containing its identity. Assume that $R$ is a normal domain, containing every element of its field of fractions that is integral over it, and that $S$ is integral over $R$: every element of $S$ is a root of a monic polynomial with coefficients in $R$. Let $\mathfrak p \subsetneq \mathfrak p'$ be prime ideals of $R$, and let $\mathfrak q'$ be a prime ideal of $S$ with $\mathfrak q' \cap R = \mathfrak p'$. Then there is a prime ideal $\mathfrak q$ of $S$ with $\mathfrak q \subseteq \mathfrak q'$ and $\mathfrak q \cap R = \mathfrak p$.

## Remarks

Mathlib states this as the [going-down instance for integral extensions of integrally closed domains](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/GoingDown.lean#L47 "instHasGoingDownOfIsDomainOfFaithfulSMulOfIsIntegralOfIsIntegrallyClosed"), with hypotheses that $S$ is a domain, the algebra map is injective, $S$ is integral over $R$, and $R$ is integrally closed. The going-down class asks for the smaller prime strictly below the contraction; the case $\mathfrak p=\mathfrak p'$ is immediate with $\mathfrak q=\mathfrak q'$, and [Ideal.exists_ideal_le_liesOver_of_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/GoingDown.lean#L49 "Ideal.exists_ideal_le_liesOver_of_le") packages both cases.

## Sources

- The Stacks Project Authors, *The Stacks Project*, Proposition 10.38.7, Tag 00H8, https://stacks.math.columbia.edu/tag/00H8 (version 58aa526; read 10 December 2026).
- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of September 1, 2013, author-hosted copy https://web.mit.edu/18.705/www/13Ed.pdf: Theorem (14.9), pp. 85–86, stated for strictly nested primes $\mathfrak p \subsetneq \mathfrak p'$.
