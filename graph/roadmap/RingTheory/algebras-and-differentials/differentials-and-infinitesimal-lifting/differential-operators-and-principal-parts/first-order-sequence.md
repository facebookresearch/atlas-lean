# The first-order principal-parts sequence of a module

Let $A\to B$ be a unital map of commutative rings and $M$ any $B$-module. With the first-factor $B$-module structure on the middle term there is a canonical short exact sequence

$$0\longrightarrow\Omega_{B/A}\otimes_B M\longrightarrow P^1_{B/A}(M)\longrightarrow M\longrightarrow0.$$

The last map is induced by $b\otimes x\mapsto bx$. The sequence asserts injectivity on the left, exactness in the middle and surjectivity on the right.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Exact pair of maps and exact sequences of groups](../../../../Algebra/modules/exact-sequence-groups.md)
- [Module of Kähler differentials](../module-of-kahler-differentials.md)
- [The diagonal quotient defining principal parts](diagonal-quotient.md)

## Proof depends on

- [The diagonal quotient defining principal parts](diagonal-quotient.md)
- [Module of Kähler differentials](../module-of-kahler-differentials.md)
- [Exact pair of maps and exact sequences of groups](../../../../Algebra/modules/exact-sequence-groups.md)

## Expansion

The proof identifies first principal parts with the first jet module and compares the map to $M$ with projection to the module component. No left-linear splitting for general $M$ is needed.

## Related results

- [The universal property of the tensor product of modules](https://github.com/facebookresearch/atlas-lean/blob/439746485007683c674b388df748a751d5bb6704/graph/roadmap/LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Sources

- H. Maakestad, [*On jets, extensions and characteristic classes II*](https://arxiv.org/pdf/1006.0593v7), arXiv:1006.0593v7, §2, pp. 2–4, and Example 3.7, Proposition 3.9 with its affine proof and the first note following it, pp. 11–12, for the classical sequence of a module.
- H. Brenner, J. Jeffries and L. Núñez-Betancourt, [*Quantifying singularities with differential operators*](https://arxiv.org/pdf/1810.04476v1), arXiv:1810.04476v1, Definition 2.19 and (2.3.1), p. 11, for the particular case of the ring as its own module, not for an arbitrary module.
