# Contraction preserves elementwise primality

Let $f:A\to B$ be a degree-preserving unital homomorphism between semirings internally graded over the same additive monoid with decidable equality. Suppose $J$ is a homogeneous left ideal of $B$ and its underlying ideal is **prime in the elementwise sense**: it is proper, and $xy\in J$ implies $x\in J$ or $y\in J$ for all $x,y\in B$.

Then $f^{-1}(J)$ is a homogeneous left ideal of $A$ whose underlying ideal is prime in that same sense. In particular the product test in $A$ quantifies over **all** elements, not just homogeneous ones. No commutativity or surjectivity is assumed, and the statement concerns contraction, not extension.

## Related results

- [Contracting a homogeneous left ideal](contraction.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HomogeneousIdeal.isPrime_comap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Maps.lean#L78 "HomogeneousIdeal.isPrime_comap").
