# The nilpotency index of the maximal ideal of a finite local ring

Let $R$ be a finite commutative local ring with $1\ne0$ and maximal ideal $\mathfrak m$. The **nilpotency index** of $\mathfrak m$ is

$$
r=\min\{n\in\mathbb Z_{>0}:\mathfrak m^n=(0)\}.
$$

The powers are ideal powers. The minimum starts at $1$, including when $\mathfrak m=(0)$.

## Depends on

- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Sum, intersection and product of two ideals](../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md), for iterated ideal multiplication.

## Proof depends on

- [Artinian ring](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-ring.md), for the descending chain condition on the ideals of the finite ring.
- [The Jacobson radical of a local ring is its maximal ideal](../../../local-rings/local-rings-and-residue-fields/jacobson-radical-of-a-local-ring.md)
- [The Jacobson radical of an Artinian ring is nilpotent](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-jacobson-radical-nilpotent.md), for the existence of a positive exponent in the defining minimum.

## Sources

- Reza Akhtar and Lucas Lee, [*Connectivity of the zero-divisor graph for finite rings*](https://msp.org/involve/2016/9-3/involve-v9-n3-p06-p.pdf), *Involve* **9** (2016), no. 3, 415–422, [doi:10.2140/involve.2016.9.415](https://doi.org/10.2140/involve.2016.9.415), §1, p. 415, for the ring convention and §3, last paragraph of p. 417, for nilpotence and the least positive exponent.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`isArtinian_of_finite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Module.lean#L115) for the finite module case applied to the ring over itself, and [`nilpotencyClass`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Nilpotent/Defs.lean#L78) and [`pos_nilpotencyClass_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Nilpotent/Defs.lean#L113) for the index of a nilpotent element of a nontrivial monoid with zero, here the maximal ideal under ideal multiplication.
