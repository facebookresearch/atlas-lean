# Reduction from the product ideal onto the principal quotient

Let $R$ be a commutative ring with identity, $I$ any ideal of $R$, and $b\in R$. Since $bI\subseteq(b)$, the $R$-linear reduction map

$$R/(bI)\longrightarrow R/(b),\qquad r+bI\longmapsto r+(b)$$

is surjective. This holds whether or not $b$ is a zero divisor.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (1.9), p. 4, for successive quotient maps attached to nested ideals.
- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.121.1, Tag 02MC](https://stacks.math.columbia.edu/tag/02MC), proof, for the surjective endpoint in the case of a principal ideal and regular factors.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.quotOfMul_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/OrderOfVanishing/Basic.lean#L81 "Ideal.quotOfMul_surjective").
