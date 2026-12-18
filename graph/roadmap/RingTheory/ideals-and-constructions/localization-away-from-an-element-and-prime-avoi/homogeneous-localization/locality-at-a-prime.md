# Homogeneous localization at a prime is local

Let $A=\bigoplus_{i\in D}A_i$ be an internally graded commutative ring with identity, where $D$ is a commutative additive monoid with decidable equality. For any prime ideal $\mathfrak p$ of $A$, form the ring of fractions in $A_{\mathfrak p}$ having homogeneous numerator and denominator of the same degree, with denominator outside $\mathfrak p$. This ring $A_{(\mathfrak p)}$ is a local ring: it has exactly one maximal ideal. This assertion needs neither a nonnegative integer grading nor a hypothesis that $\mathfrak p$ is a point of the projective spectrum.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Algebra, Lemma 10.57.5](https://stacks.math.columbia.edu/tag/00JR), the expression as an ordinary localization at a prime of a degree-zero chart for a point of Proj; that source treats homogeneous primes in Proj, not arbitrary primes and degree monoids.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HomogeneousLocalization.isLocalRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/HomogeneousLocalization.lean#L588 "HomogeneousLocalization.isLocalRing").
