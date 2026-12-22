# The extended valuation agrees on the original field

Let $v:K\to\Gamma_0$ be a valuation on a field $K$ with its valuation uniformity, where $\Gamma_0$ is a linearly ordered commutative group with zero. Let $H_0\subseteq\Gamma_0$ consist of the values attained by $v$: the nonzero values form a subgroup, and zero is included. On the separated uniform completion $\widehat K$, first extend the restricted map $K\to H_0$ to an $H_0$-valued map. Composing it with the inclusion $H_0\hookrightarrow\Gamma_0$ gives the extended valuation $\widehat v$. For the canonical map $\iota:K\to\widehat K$, one has $\widehat v(\iota(x))=v(x)$ for every $x\in K$. The attained values need not exhaust $\Gamma_0$.

## Idea

Passing to Cauchy limits can add field elements but should not rescale the values already assigned. This identity compares the old and new valuations in the same target group.

## Statements

- [The extended valuation on embedded field elements (`Valued.extensionValuation_apply_coe`)](the-extended-valuation-on-embedded-field-element.md)

## In Mathlib

- [Agreement on field elements for the extension of a valuation compatible with a valuative relation and its topology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/ValuativeRel/Completion.lean#L289 "Valuation.extension_apply_coe")
