# Completion of valued fields

Let $K$ be a valued field with valuation $v$ in a linearly ordered commutative group with zero, using its valuation uniformity. Write $\widehat K$ for the separated uniform completion and $\widehat v$ for the valuation on it extending the restricted valuation back to the original value group with zero. Then $\widehat v(\iota(x))=v(x)$ for every $x\in K$, where $\iota:K\to\widehat K$ is the canonical map.

## Idea

Passing to Cauchy limits can add field elements but should not rescale the values already assigned. This identity compares the old and new valuations in the same target group.

## Statements

- [The extended valuation on embedded field elements (`Valued.extensionValuation_apply_coe`)](the-extended-valuation-on-embedded-field-element.md)

## In Mathlib

- [The induced comparison of values on a completed field with a compatible valuative topology and additive uniformity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/ValuativeRel/Completion.lean#L448 "UniformSpace.Completion.valuativeRel")
