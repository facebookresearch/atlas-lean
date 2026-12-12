# Homogeneous bounds and prime intersections

An ideal can be bounded from below and from above by homogeneous ideals: the core is the largest one inside it, and the hull is the smallest one around it. For prime ideals in a commutative ring with suitably ordered degrees, taking the core preserves primality. Consequently, to compute the radical of a homogeneous ideal, it suffices to intersect the homogeneous primes containing it.

## Bounds in a graded semiring

- [The greatest homogeneous left ideal inside an ideal](core-containment.md)
- [The least homogeneous left ideal containing an ideal](hull-containment.md)

## Primes in a graded commutative ring

- [The homogeneous core of a prime ideal is prime](prime-core.md)
- [The radical as an intersection of homogeneous primes](radical-by-homogeneous-primes.md)

## Related results

- [The homogeneous core of an ideal](https://github.com/facebookresearch/atlas-lean/blob/756084124bba2c6a555d837046908f321601849d/graph/roadmap/RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/homogeneous-core.md)
- [The homogeneous hull of an ideal](https://github.com/facebookresearch/atlas-lean/blob/756084124bba2c6a555d837046908f321601849d/graph/roadmap/RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/homogeneous-hull.md)
- [Testing primality using only homogeneous elements](https://github.com/facebookresearch/atlas-lean/blob/756084124bba2c6a555d837046908f321601849d/graph/roadmap/RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/testing-primality-on-homogeneous-pairs.md)
- [The radical of a homogeneous ideal is homogeneous](https://github.com/facebookresearch/atlas-lean/blob/756084124bba2c6a555d837046908f321601849d/graph/roadmap/RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/radical-preserves-homogeneity.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../../products-and-powers-of-ideals/radical-intersection-primes.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Theorem (3.29), p. 14: the ordinary radical as the intersection of **all** prime ideals containing an ideal of a commutative ring. This is the ungraded comparison, not the restriction to homogeneous primes.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [universal property of the core](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Ideal.lean#L425-L433), [universal property of the hull](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Ideal.lean#L530-L539), and [prime cores and the homogeneous-prime intersection](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Radical.lean#L145-L164).
