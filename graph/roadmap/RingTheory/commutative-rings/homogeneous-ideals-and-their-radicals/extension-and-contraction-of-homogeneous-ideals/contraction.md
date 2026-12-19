# Contracting a homogeneous left ideal

Let $A,B$ be unital semirings internally graded over a common additive monoid $D$ with decidable equality, and let $f:A\to B$ preserve the semiring operations, the identity and every degree. If $J$ is a homogeneous left ideal of $B$, its **contraction** to $A$ is the homogeneous left ideal

$$f^*J=\{a\in A:f(a)\in J\}.$$

In contrast to extension, no generation step is needed: the underlying set is the ordinary preimage. Homogeneity means that each component of an element of this preimage also belongs to it. No injectivity or surjectivity of $f$ is assumed.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, §1, p. 3, paragraph before Exercise (1.5), for the underlying definition of contraction for ordinary ideals of commutative rings, not the homogeneity assertion for semirings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HomogeneousIdeal.comap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Maps.lean#L52 "HomogeneousIdeal.comap").
