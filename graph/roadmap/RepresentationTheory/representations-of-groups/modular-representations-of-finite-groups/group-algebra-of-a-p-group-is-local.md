# The group algebra of a finite p-group in characteristic p is local

Let $k$ be a field of prime characteristic $p$ and let $P$ be a finite $p$-group. The ring $k[P]$ is local: it has a unique maximal left ideal.

## Depends on

- [Group algebra of a finite group](group-algebra-of-a-finite-group.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [A finite group is a p-group exactly when its order is a power of p](../../../GroupTheory/finite-p-groups/basic-structure-of-finite-p-groups/a-finite-group-is-a-p-group-exactly-when-its-order-is-a-power-of-p.md)
- [A unital ring is local precisely when its radical quotient is a division ring](locality-and-the-radical-quotient.md)

## Proof depends on

- [The radical of a finite p-group algebra is the augmentation ideal](radical-of-a-p-group-algebra.md), to identify the radical
- [Augmentation ideal of a group algebra](group-algebra-augmentation-ideal.md), since the augmentation maps onto the field $k$ and has kernel $I_P$
- [A unital ring is local precisely when its radical quotient is a division ring](locality-and-the-radical-quotient.md), applied with radical quotient $k$

## Mathlib ingredient

The [first isomorphism theorem for a surjective ring homomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Operations.lean#L89 "RingHom.quotientKerEquivOfSurjective") identifies the quotient by the augmentation kernel with $k$.

## Sources

- Peter Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s prepublication version of 23 February 2016, §11.1, paragraph after the proof of Proposition 11.1.3, p. 190.
