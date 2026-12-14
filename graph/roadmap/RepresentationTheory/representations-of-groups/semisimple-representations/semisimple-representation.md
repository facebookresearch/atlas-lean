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

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, <https://arxiv.org/abs/0901.0827v5>: Definition 2.1, p. 23, and the wording "isomorphic to a direct sum of irreducible representations" in Proposition 2.16 (4), p. 27; Definitions 1.9, 1.12 and 1.14, pp. 7–8; representations of groups as representations of the group algebra, Example 1.19 (3), p. 10, and the opening of §3, p. 33. Published as Student Mathematical Library 59, American Mathematical Society, 2011; numbering and pages here are those of the arXiv version. (not read; unverified)
