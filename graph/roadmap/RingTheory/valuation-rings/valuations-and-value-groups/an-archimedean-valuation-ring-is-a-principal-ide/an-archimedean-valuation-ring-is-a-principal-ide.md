# An Archimedean valuation ring is a principal ideal ring exactly when its value range has a gap

Let $v$ be a multiplicative valuation on a field $K$ with values in a linearly ordered commutative group with zero. Let $O$ be a commutative ring embedded in $K$ with image exactly the elements of value at most one. Suppose the multiplicative range of $v$ is Archimedean: powers of every value greater than one eventually dominate any given nonzero value. Every ideal of $O$ is principal if and only if the ordered set of values attained by $v$, including zero, is not dense: there are two distinct ordered values with no attained value strictly between them. No nontriviality hypothesis on $v$ is needed: if the attained values are only $0$ and $1$, no attained value exceeds one, so the Archimedean condition holds vacuously; $0<1$ witnesses that the attained values are not dense; and every element of $K$ has value at most one, so $O$ is identified with $K$ and every ideal is principal.

## Sources

- Mathlib, [`Valuation.Integers.isPrincipalIdealRing_iff_not_denselyOrdered`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/Archimedean.lean#L69 "Valuation.Integers.isPrincipalIdealRing_iff_not_denselyOrdered").
