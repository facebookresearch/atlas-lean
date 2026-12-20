# An Archimedean valuation ring is a principal ideal ring exactly when its value range has a gap

Let $v$ be a multiplicative valuation on a field $K$ with values in a linearly ordered commutative group with zero. Let $O$ be a commutative ring embedded in $K$ with image exactly the elements of value at most one. Suppose the multiplicative range of $v$ is Archimedean: powers of every value greater than one eventually dominate any given nonzero value. Every ideal of $O$ is principal if and only if the ordered set of values attained by $v$, including zero, is not dense: there are two distinct ordered values with no attained value strictly between them.

## Sources

- Mathlib, [`Valuation.Integers.isPrincipalIdealRing_iff_not_denselyOrdered`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/Archimedean.lean#L69 "Valuation.Integers.isPrincipalIdealRing_iff_not_denselyOrdered").
