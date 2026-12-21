# Flatness of the multiplication map for a tower of rings

Let $A\to B\to C$ be unital maps of commutative rings. Assume the multiplication map for $B$ over $A$ is flat and the multiplication map for $C$ over $B$ is flat. Then the multiplication map $C\otimes_A C\to C$ is flat. This implication does not require either of the structural maps $A\to B$ or $B\to C$ to be flat.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Tensor square as a commutative ring](../../../modules/flatness-and-faithfully-flat-descent/descent-coface-maps/r.md)
- [The multiplication homomorphism from a tensor square](multiplying-the-tensor-factors.md)
- [Ideal criterion for flatness of a module over a commutative ring](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flatness-ideal-criterion.md)
- [Scalar extension and restriction of commutative algebras](../../../../Algebra/categories-of-algebraic-structures/rings-and-algebras/extend-restrict-scalars-adj.md)

## Proof depends on

- [Flatness after extension of scalars](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flatness-after-extending-scalars.md)
- [Flatness after restriction of scalars](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flatness-after-restricting-scalars.md)
- [Scalar extension and restriction of commutative algebras](../../../../Algebra/categories-of-algebraic-structures/rings-and-algebras/extend-restrict-scalars-adj.md)
- [Universal-property criterion for a pushout square of algebras](../../tensor-products-and-base-change-of-algebras/is-pushout-of-forall-exists-unique-alg-h.md)
- [The multiplication homomorphism from a tensor square](multiplying-the-tensor-factors.md)

## Expansion

Identify $C\otimes_B C$ with $(C\otimes_A C)\otimes_{B\otimes_A B}B$. Then $C\otimes_A C\to C\otimes_B C$ is flat by base change of the assumed-flat multiplication map for $B/A$, and $C\otimes_B C\to C$ is flat by the hypothesis for $C/B$. Their composite is multiplication over $A$, hence is flat. Relevant formal inputs are [RingHom.Flat.mapOfCompatibleSMul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RingHom/Flat.lean#L249 "RingHom.Flat.mapOfCompatibleSMul") and [RingHom.Flat.comp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RingHom/Flat.lean#L45 "RingHom.Flat.comp").

## Sources

- O. Gabber and L. Ramero, *Almost Ring Theory*, Springer Lecture Notes in Mathematics 1800 (2003) (not read; unverified)
- O. Gabber and L. Ramero, [*Almost Ring Theory*](https://arxiv.org/abs/math/0201175v3), arXiv:math/0201175v3: Definition 3.1.1(iii)–(iv) and Lemma 3.1.2(i)–(ii), p. 39; Example 2.1.2(ii), p. 7. Part (ii) of the lemma gives the composition step in the ordinary-ring case of the example.
- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercises (9.11)–(9.12), p. 55, and their solutions, p. 189, for the base-change and restriction-of-scalars flatness inputs.
