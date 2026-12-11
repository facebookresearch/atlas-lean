# Raising a principal Hahn unit to a binomial-ring exponent

Let $R$ be a commutative binomial ring with identity. Let $G$ be a linearly ordered additive commutative monoid in which translation preserves and reflects order. A **principal Hahn unit** is a unit $x$ of the Hahn series ring over $R$ on $G$ for which $x-1$ has positive order, with the zero series assigned order $+\infty$. For any $s\in R$, the power $x^s$ in this subgroup is the principal unit whose underlying series is

$$\sum_{n\ge0}\binom{s}{n}(x-1)^n.$$

The formal sum is placed in the subgroup by the positive order of its difference from one. The exponent is a ring element, not necessarily a natural number; both the coefficient ring and the exponent ring here are $R$.

## Sources

- G. A. Edgar, [*Transseries for Beginners*](https://people.math.osu.edu/edgar.2/preprints/trans_begin/beginners.pdf), author’s preprint, Definition 3.87, p. 30, for the real-exponent, small-transseries case; the general power here is the one defined on principal units over a binomial ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.binomial_power](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Binomial.lean#L102 "HahnSeries.binomial_power").
