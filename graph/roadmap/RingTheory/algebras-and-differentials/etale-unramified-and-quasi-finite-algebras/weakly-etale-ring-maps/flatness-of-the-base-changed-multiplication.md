# Flatness of the multiplication map after base change

Let $A\to B$ and $A\to C$ be maps of commutative rings with identity, and put $D=C\otimes_A B$, with $C$ acting through the first factor. Suppose $B$ is flat over $B\otimes_A B$ via multiplication. Then $D$ is flat over $D\otimes_C D$ via multiplication. Neither $B$ nor $C$ is assumed flat over $A$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Tensor square as a commutative ring](../../../modules/flatness-and-faithfully-flat-descent/descent-coface-maps/r.md)
- [The multiplication homomorphism from a tensor square](multiplying-the-tensor-factors.md)
- [Ideal criterion for flatness of a module over a commutative ring](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flatness-ideal-criterion.md)
- [Scalar extension and restriction of commutative algebras](../../../../Algebra/categories-of-algebraic-structures/rings-and-algebras/extend-restrict-scalars-adj.md)
- [Flatness of a ring homomorphism](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flat-ring-homomorphism.md)

## Proof depends on

- [Cancelling an intermediate scalar extension in a tensor product of algebras](../../tensor-products-and-base-change-of-algebras/pushouts-of-algebras/cancel-tensor-base-change.md)
- [Reassociating tensor products of algebras over two scalar rings](../../tensor-products-and-base-change-of-algebras/pushouts-of-algebras/reassociate-algebra-tensors.md)
- [Tensoring a flat algebra map on the left](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/tensoring-a-flat-map-on-the-left.md)
- [Flatness under precomposition by a bijective ring map](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/precomposition-by-a-ring-isomorphism.md)

## Expansion

- Compatibility of the tensor-square comparison $D\otimes_C D\simeq C\otimes_A(B\otimes_A B)$ with multiplication: under this isomorphism, multiplication in $D$ corresponds to $\mathrm{id}_C\otimes_A\mu_{B/A}$, where $\mu_{B/A}$ is multiplication in $B$.

## Related results

- [Flatness after extension of scalars](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flatness-after-extending-scalars.md)
- [Universal-property criterion for a pushout square of algebras](../../tensor-products-and-base-change-of-algebras/is-pushout-of-forall-exists-unique-alg-h.md)

## Sources

- The Stacks Project Authors, [*The Stacks Project*](https://github.com/stacks/stacks-project/tree/58aa52616ac4dd2abbe09658e4f090f126371076), revision `58aa52616ac4dd2abbe09658e4f090f126371076` (9 December 2026), *More on Algebra*, [Tag 092H](https://stacks.math.columbia.edu/tag/092H), [part (1) and its proof](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/more-algebra.tex#L30303-L30320), for the multiplication condition alone, with the base ring on the right in the tensor product.
- The Stacks Project Authors, [*The Stacks Project*](https://github.com/stacks/stacks-project/tree/58aa52616ac4dd2abbe09658e4f090f126371076), revision `58aa52616ac4dd2abbe09658e4f090f126371076` (9 December 2026), *Algebra*, [Tag 00HI](https://stacks.math.columbia.edu/tag/00HI), [statement and proof](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L8889-L8900), for extension of a flat module.
- The Mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`RingHom.Flat.isStableUnderBaseChange`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RingHom/Flat.lean#L65), for stability of flat ring maps, and the [base-change instance for weakly étale algebras](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/Weakly.lean#L61-L72), for the tensor comparison with the base ring on the left. The instance assumes both flatness conditions.
- Ofer Gabber and Lorenzo Ramero, [*Almost Ring Theory*](https://arxiv.org/pdf/math/0201175v3), arXiv:math/0201175v3 (22 July 2002), Example 2.1.2(ii), p. 7, Definition 3.1.1(iii)–(iv) and Lemma 3.1.2(i)–(ii), p. 39. The ordinary-ring specialization uses (i) for base change; (ii) concerns composition. [Springer, Lecture Notes in Mathematics **1800** (2003)](https://doi.org/10.1007/b10047) (not read; unverified).
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (9.11), p. 55, and solution, p. 189, for module flatness under scalar extension.
