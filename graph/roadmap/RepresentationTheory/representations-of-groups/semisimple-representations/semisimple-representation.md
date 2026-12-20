# Semisimple representation

Let $A$ be a nonzero associative algebra with a unit over a field $k$. A representation $V$ of
$A$ (a left $A$-module) is *semisimple*, or *completely reducible*, if it is a direct sum of
irreducible representations of $A$, that is, if $V$ is isomorphic to the direct sum of a family of
irreducible representations of $A$. Here a representation is irreducible if it is nonzero and its
only subrepresentations are $0$ and itself.

A representation of a group $G$ over $k$, a $k$-vector space with a group homomorphism
$G \to GL(V)$, is the same as a representation of the group algebra $k[G]$, so this also defines
semisimple, or completely reducible, representations of $G$.

## Depends on

- [Module over a semiring](../../../Algebra/modules/module.md), for representations of $A$ as left $A$-modules
- [Simple module over a ring](../../../Algebra/modules/simple-module.md), for irreducible representations, which are the simple $A$-modules

## Remarks

Mathlib's [semisimple representations](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Semisimple.lean#L33 "Representation.IsSemisimpleRepresentation")
of a monoid over a field are defined instead by asking that every subrepresentation have a
complementary subrepresentation.

## Sources

- P. Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), version of 23 February 2016, §1.2, pp. 7–8 (simple modules and the direct-sum definition of semisimplicity).
- E. Kowalski, [*Representation theory*](https://people.math.ethz.ch/~kowalski/representation-theory.pdf), version of 17 February 2017, §3.1, pp. 98–99, including Proposition 3.1.3 (algebra representations and the group algebra for an arbitrary group and field).
- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, Definitions 1.9, 1.12 and 1.14, pp. 7–8 (not read; unverified); Example 1.19(3), p. 10; Definition 2.1, p. 23; Proposition 2.16(4), p. 27; opening of §3, p. 33. (not read; unverified)
