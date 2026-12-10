# The augmentation ideal of a finite p-group in characteristic p is nilpotent

For a finite $p$-group $P$ and a field $k$ of characteristic $p$, where $p$ is prime, there is a positive integer $m$ with $I_P^m=0$ in $k[P]$. Here $I_P$ is the augmentation ideal.

## Depends on

- [Group algebra of a finite group](group-algebra-of-a-finite-group.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [A finite group is a p-group exactly when its order is a power of p](../../../GroupTheory/finite-p-groups/basic-structure-of-finite-p-groups/a-finite-group-is-a-p-group-exactly-when-its-order-is-a-power-of-p.md)
- [Augmentation ideal of a group algebra](group-algebra-augmentation-ideal.md)

## Proof depends on

- [The radical of a finite p-group algebra is the augmentation ideal](radical-of-a-p-group-algebra.md)

## Expansion

Prerequisite still to attach: the Jacobson radical of a finite-dimensional algebra over a field is nilpotent (Webb, Proposition 6.3.2(3c)).

## Remarks

The nilpotence of the radical used here holds more generally for Artinian rings: [`IsArtinianRing.isNilpotent_jacobson`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Ring.lean#L54 "IsArtinianRing.isNilpotent_jacobson").

## Sources

- Peter Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s prepublication version of 23 February 2016, §6.3, Proposition 6.3.2(3c), p. 91, and Proposition 6.3.3(3), final assertion, p. 92.
