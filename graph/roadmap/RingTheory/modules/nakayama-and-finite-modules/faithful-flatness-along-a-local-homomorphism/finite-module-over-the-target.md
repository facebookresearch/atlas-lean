# Testing faithful flatness over the source for a finite module over the target

Let $A$ and $B$ be commutative local rings with identity, with maximal ideals $\mathfrak m$ and $\mathfrak n$. Let $\varphi:A\to B$ be a local homomorphism: it preserves the identity and sends $\mathfrak m$ into $\mathfrak n$. Give a finitely generated $B$-module $M$ its $A$-module structure through $\varphi$. Then

$$M\text{ is faithfully flat over }A\quad\Longleftrightarrow\quad M\text{ is flat over }A\text{ and }M\ne0.$$

Faithful flatness means that $M\otimes_A-$ preserves exact sequences and distinguishes distinct $A$-linear maps with the same source and target. Finite generation is over $B$; flatness is tested over $A$. No flatness of $M$ over $B$ or finite generation of $B$ over $A$ is assumed.

## Depends on

- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md), for the two local rings.
- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md), for their maximal ideals and residue fields.
- [Module over a semiring](../../../../Algebra/modules/module.md), with scalars restricted along the given ring map.
- [Finitely generated module](../../finitely-generated-module.md), applied over the target ring.
- [Ideal criterion for flatness of a module over a commutative ring](../../flat-modules-and-exact-tensor-products/flatness-ideal-criterion.md), applied over the source ring.
- [The universal property of the tensor product of modules](../../../../LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [Exact pair of maps and exact sequences of groups](../../../../Algebra/modules/exact-sequence-groups.md), for exactness on the underlying additive groups of modules.

## Proof depends on

- [Local Nakayama: vanishing over the residue field](../local-nakayama.md), applied over $B$ to the finite $B$-module $M$.
- [Tensoring a module with a quotient of its base ring](../../../../LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/quotient-ring.md), for the residue fibres over $A$ and $B$.
- [Quotient module](../../../../Algebra/modules/quotient-module.md), for the comparison from $M/\mathfrak m M$ onto $M/\mathfrak n M$.
- [Interchanging the two factors of a tensor product](../../../../LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/symmetry.md), to interchange the residue field and the module in a tensor product.
- [Tensoring with the base semiring recovers the semimodule](../../../../LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/base-ring-as-tensor-unit.md), to test a faithful tensor functor on the nonzero base module.

## Expansion

Supply the maximal-ideal fibre test for a flat module from Exercise (9.4) and the local-map containment $\mathfrak mB\subseteq\mathfrak n$ from (10.18), as used in the solution of (10.19).

## Related results

- [Faithfully flat module](https://github.com/facebookresearch/atlas-lean/blob/1768ef0e0a29c734ce2f5eb7e77e7801e43bab38/graph/roadmap/RingTheory/modules/flat-modules-and-exact-tensor-products/faithfully-flat-module.md), for the maximal-ideal test for faithful flatness.
- [Faithful flatness tested on nonzero modules](https://github.com/facebookresearch/atlas-lean/blob/1768ef0e0a29c734ce2f5eb7e77e7801e43bab38/graph/roadmap/RingTheory/modules/flat-modules-and-exact-tensor-products/faithful-flatness-and-nonzero-modules.md), for the test on all nonzero modules.
- [A faithfully flat tensor factor reflects exactness](https://github.com/facebookresearch/atlas-lean/blob/daf86fa32d38215cbf0b4c9e13e3a06bffb654d2/graph/roadmap/RingTheory/modules/flat-modules-and-exact-tensor-products/faithfully-flat-detection-and-descent/exactness-before-tensoring.md), for reflection of exactness once faithful flatness is known.

## Sources

- This equivalence is posed as an exercise in Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Exercise (10.19), p. 62; solution p. 193. See (10.18), p. 62, for the local homomorphism condition, and (9.4)–(9.5), p. 55, for the residue-field test and faithful flatness.
