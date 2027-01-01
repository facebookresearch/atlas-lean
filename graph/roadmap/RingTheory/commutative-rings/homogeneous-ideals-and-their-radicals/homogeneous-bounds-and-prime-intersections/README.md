# The radical of a homogeneous ideal as an intersection of homogeneous primes

Let $A$ be a commutative ring with identity, internally graded over a linearly ordered commutative additive monoid in which translation preserves and reflects the order. For every homogeneous ideal $I$ of $A$, the ordinary radical $\sqrt I$ is the intersection of the homogeneous prime ideals of $A$ that contain $I$; when $I=A$ there are none, and the intersection is $A$.

## Idea

An ideal is bounded from below and from above by homogeneous ideals: its homogeneous core is the largest homogeneous ideal inside it, and its homogeneous hull is the smallest one around it. Under the order hypothesis on the degrees, the core of any prime ideal is again prime. If a prime $P$ contains a homogeneous ideal $I$, then $I$ lies in the core of $P$, which is a homogeneous prime inside $P$. So, in the classical description of $\sqrt I$ as the intersection of all primes containing $I$, the homogeneous primes alone already give the same intersection.

## Statements

- [The radical as an intersection of homogeneous primes](radical-by-homogeneous-primes.md)
- [The homogeneous core of a prime ideal is prime](prime-core.md)
- [The greatest homogeneous left ideal inside an ideal](core-containment.md)
- [The least homogeneous left ideal containing an ideal](hull-containment.md)

## Related results

- [The homogeneous core of an ideal](https://github.com/facebookresearch/atlas-lean/blob/756084124bba2c6a555d837046908f321601849d/graph/roadmap/RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/homogeneous-core.md)
- [The homogeneous hull of an ideal](https://github.com/facebookresearch/atlas-lean/blob/756084124bba2c6a555d837046908f321601849d/graph/roadmap/RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/homogeneous-hull.md)
- [Testing primality using only homogeneous elements](https://github.com/facebookresearch/atlas-lean/blob/756084124bba2c6a555d837046908f321601849d/graph/roadmap/RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/testing-primality-on-homogeneous-pairs.md)
- [The radical of a homogeneous ideal is homogeneous](https://github.com/facebookresearch/atlas-lean/blob/756084124bba2c6a555d837046908f321601849d/graph/roadmap/RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/radical-preserves-homogeneity.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../../ideals-and-ideal-operations/products-and-powers-of-ideals/radical-intersection-primes.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Theorem (3.29), p. 14: the ordinary radical as the intersection of **all** prime ideals containing an ideal of a commutative ring. This is the ungraded comparison, not the restriction to homogeneous primes.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [universal property of the core](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Ideal.lean#L425-L433), [universal property of the hull](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Ideal.lean#L530-L539), and [prime cores and the homogeneous-prime intersection](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Radical.lean#L145-L164).
