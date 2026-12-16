# Uniformizers for a discrete valuation

Let $w:A\to\Gamma_0$ be a rank-one discrete multiplicative valuation on a ring $A$ with
identity, with values in a linearly ordered commutative group with zero. Let $\gamma$ denote
the generator of its value subgroup below $1$. An element $\pi\in A$ is a **uniformizer**
for $w$ if $w(\pi)=\gamma$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013 version, §23.1, p. 138, definition of a local uniformizing parameter.

Altman–Kleiman define a uniformizing parameter for the normalized additive valuation on a field by value $1$; their valuation on zero is $+\infty$.

- Pinned formal statement: [Valuation.IsUniformizer](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/Discrete/Basic.lean#L191 "Valuation.IsUniformizer").
- Generator in the surjective multiplicative-integer convention: [Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/Discrete/Basic.lean#L178 "Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective").
