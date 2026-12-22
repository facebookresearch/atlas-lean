# Which elements of the base ring become units?

Let $R$ be a commutative ring with identity and let $S\subseteq R$ contain $1$ and be closed under multiplication. Its saturation $\operatorname{Sat}(S)$ consists of the elements $x$ for which $xy\in S$ for some $y\in R$. Let $\iota:R\to A$ exhibit the commutative $R$-algebra $A$ as a localization at $S$.

For every $x\in R$,

$$x\in\operatorname{Sat}(S)\quad\Longleftrightarrow\quad \iota(x)\in A^\times.$$

Thus the test on $x$ is whether it divides some denominator in $R$, not whether $x$ itself was put in $S$. No injectivity of $\iota$ is assumed.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (3.15) and Exercise (3.17)(1), p. 13, for saturation; Exercise (11.9)(2), p. 67 (solution p. 196), for the inverse image of the unit group in the usual ring of fractions. The exercise is posed with multiplicative subsets $S\subseteq T$.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsLocalization.mem_saturation_iff_isUnit_algebraMap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Saturation.lean#L27 "IsLocalization.mem_saturation_iff_isUnit_algebraMap").
