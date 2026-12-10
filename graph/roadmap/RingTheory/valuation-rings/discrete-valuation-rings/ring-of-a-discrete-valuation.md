# The ring defined by a discrete valuation

Let $K$ be a field, and $w:K\to\Gamma_0$ a multiplicative valuation into a linearly
ordered commutative group with zero. Assume that its value subgroup is cyclic and nontrivial.
Then its valuation subring

$$
\{x\in K:w(x)\leq1\}
$$

is a discrete valuation ring.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013 version, §23.1, p. 138, the subring after (23.1.2) and the principal ideal assertion (23.1.3).
- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, [Definition 10.50.13(3) (Tag 00IE)](https://stacks.math.columbia.edu/tag/00IE).

Altman–Kleiman §23.1 gives the normalized additive formulation, in which membership means that the value is nonnegative.

- Pinned formal statement: [Valuation.valuationSubring_isDiscreteValuationRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/Discrete/Basic.lean#L440 "Valuation.valuationSubring_isDiscreteValuationRing").
