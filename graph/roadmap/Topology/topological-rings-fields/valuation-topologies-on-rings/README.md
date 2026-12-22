# Valuation topologies on rings

Let $R$ be a ring with a valuative relation (comparison of elements by valuation size) and let $v$ be its canonical valuation into its value group with zero. A topology on $R$ is valuative if, for every $x\in R$, a set is a neighbourhood of $x$ exactly when it contains $x+\{z:v(z)<\gamma\}$ for some nonzero invertible value $\gamma$ of that group.

## Idea

The value scale need not be the real line. Comparisons with the invertible radii already say how to shrink a neighbourhood, and translating the tests at zero produces the tests at any other point.

## Statements

- [Neighbourhoods determined by a valuation comparison (`IsValuativeTopology`)](neighbourhoods-determined-by-a-valuation-compari.md)

## In Mathlib

- [A valuation bundled with an additive uniformity whose zero neighbourhoods are determined by valuation balls](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Valued/ValuationTopology.lean#L123 "Valued")
- [Agreement of the induced bundled valuation with the canonical valuation of a valuative relation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Valued/ValuativeRel.lean#L65 "IsValuativeTopology.v_eq_valuation")
- [The copy of a ring associated to a chosen valuation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Valued/WithVal.lean#L43 "WithVal")
- [Powers of elements of value less than one tend to zero for a multiplicatively Archimedean value group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Valued/WithZeroMulInt.lean#L30 "Valued.tendsto_zero_pow_of_v_lt_one")
