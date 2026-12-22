# Conditional independence

Let $μ$ be a finite measure on a standard Borel space and let $𝓖$ be a sub-σ-algebra. Write $K(ω,A)$ for the mass assigned to a set $A$ by the conditional expectation kernel given $𝓖$ at outcome $ω$. Two families of sets are conditionally independent if for every $A$ in the first and $B$ in the second, $K(ω,A∩B)=K(ω,A)K(ω,B)$ for almost every $ω$ under $μ$ trimmed to $𝓖$. The kernel masses are extended nonnegative reals; the definition does not require the sets in either family to be measurable.

## Idea

The two probabilities on the right are computed using the same conditioning outcome. Unconditional independence would instead compare the single marginal masses.

## Statements

- [Factorization under the conditional kernel](factorization-under-the-conditional-kernel.md) (`ProbabilityTheory.CondIndepSets`)
