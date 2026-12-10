# Going down for integral extensions of a normal domain

Let $R \subseteq S$ be an inclusion of integral domains, with $R$ a subring of $S$ containing its identity. Assume that $R$ is a normal domain, containing every element of its field of fractions that is integral over it, and that $S$ is integral over $R$: every element of $S$ is a root of a monic polynomial with coefficients in $R$. Let $\mathfrak p \subseteq \mathfrak p'$ be prime ideals of $R$, and let $\mathfrak q'$ be a prime ideal of $S$ with $\mathfrak q' \cap R = \mathfrak p'$. Then there is a prime ideal $\mathfrak q$ of $S$ with $\mathfrak q \subseteq \mathfrak q'$ and $\mathfrak q \cap R = \mathfrak p$.

## Remarks

Mathlib's [Ideal.exists_ideal_le_liesOver_of_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/GoingDown.lean#L49 "Ideal.exists_ideal_le_liesOver_of_le") lifts the smaller prime below the specified upstairs prime, including when the two base primes are equal. The [going-down instance for integral extensions of integrally closed domains](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/GoingDown.lean#L47) supplies the going-down hypothesis: the upper ring is a domain, the inclusion gives a faithful scalar action, the extension is integral, and the base is integrally closed.

## Sources

- The Stacks Project Authors, *The Stacks Project*, Proposition 10.38.7, Tag 00H8, https://stacks.math.columbia.edu/tag/00H8 (version 58aa526; read 10 December 2026).
- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of September 1, 2013, author-hosted copy https://web.mit.edu/18.705/www/13Ed.pdf: Theorem (14.9), pp. 85–86, stated for strictly nested primes $\mathfrak p \subsetneq \mathfrak p'$. Its proof uses Theorem (10.28), p. 64, the Determinant Trick (10.2), p. 60, Lemma (14.7) and Proposition (14.8), p. 85, on the minimal polynomial of an element integral over a normal domain, and Corollary (11.20)(2), p. 69, for the primes of a localization.
