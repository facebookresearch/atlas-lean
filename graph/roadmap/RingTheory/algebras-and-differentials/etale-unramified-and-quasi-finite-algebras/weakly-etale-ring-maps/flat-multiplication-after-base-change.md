# Flatness of the multiplication map after base change

Let $A\to B$ and $A\to C$ be maps of commutative rings with identity, and put $D=C\otimes_A B$, with $C$ acting through the first factor. Suppose $B$ is flat over $B\otimes_A B$ via multiplication. Then $D$ is flat over $D\otimes_C D$ via multiplication. Neither $B$ nor $C$ is assumed flat over $A$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Tensor square as a commutative ring](../../../modules/flatness-and-faithfully-flat-descent/descent-coface-maps/r.md)
- [The multiplication homomorphism from a tensor square](multiplying-the-tensor-factors.md)
- [Ideal criterion for flatness of a module over a commutative ring](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flatness-ideal-criterion.md)
- [Scalar extension and restriction of commutative algebras](../../../../Algebra/categories-of-algebraic-structures/rings-and-algebras/extend-restrict-scalars-adj.md)

## Proof depends on

- [Flatness after extension of scalars](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flatness-after-extending-scalars.md)
- [Scalar extension and restriction of commutative algebras](../../../../Algebra/categories-of-algebraic-structures/rings-and-algebras/extend-restrict-scalars-adj.md)
- [Universal-property criterion for a pushout square of algebras](../../tensor-products-and-base-change-of-algebras/is-pushout-of-forall-exists-unique-alg-h.md)
- [The multiplication homomorphism from a tensor square](multiplying-the-tensor-factors.md)

## Expansion

Identify the multiplication map for $D/C$ with the scalar extension to $C$ of the multiplication map for $B/A$. The other proof input is preservation of flat ring maps under arbitrary base change; the flatness criterion here is [RingHom.Flat.isStableUnderBaseChange](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RingHom/Flat.lean#L65 "RingHom.Flat.isStableUnderBaseChange").

## Sources

- O. Gabber and L. Ramero, *Almost Ring Theory*, Springer Lecture Notes in Mathematics 1800 (2003) (not read; unverified)
- O. Gabber and L. Ramero, [*Almost Ring Theory*](https://arxiv.org/abs/math/0201175v3), arXiv:math/0201175v3: Definition 3.1.1(iii)–(iv) and Lemma 3.1.2(i)–(ii), p. 39; Example 2.1.2(ii), p. 7. Part (i) of the lemma gives the base-change step in the ordinary-ring case of the example.
- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (9.11), p. 55, and its solution, p. 189, for the preservation of module flatness under scalar extension.
