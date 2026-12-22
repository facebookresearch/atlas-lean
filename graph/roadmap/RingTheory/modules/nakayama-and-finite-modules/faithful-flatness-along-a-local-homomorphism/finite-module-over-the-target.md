# Testing faithful flatness over the source for a finite module over the target

Let $A$ and $B$ be commutative local rings with identity, with maximal ideals $\mathfrak m$ and $\mathfrak n$. Let $\varphi:A\to B$ be a local homomorphism: it preserves the identity and sends $\mathfrak m$ into $\mathfrak n$. Give a finitely generated $B$-module $M$ its $A$-module structure through $\varphi$. Then

$$M\text{ is faithfully flat over }A\quad\Longleftrightarrow\quad M\text{ is flat over }A\text{ and }M\ne0.$$

Faithful flatness means that $M\otimes_A-$ preserves exact sequences and distinguishes distinct $A$-linear maps with the same source and target. Finite generation is over $B$; flatness is tested over $A$. No flatness of $M$ over $B$ or finite generation of $B$ over $A$ is assumed.

## Depends on

- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md), for the two local rings.
- [Maximal ideal criteria for a homomorphism of commutative local semirings](../../../local-rings/local-rings-and-residue-fields/maximal-ideals-and-local-homomorphisms.md), for a local homomorphism (condition 2: $\varphi(\mathfrak m)\subseteq\mathfrak n$).
- [Module over a semiring](../../../../Algebra/modules/module.md), with scalars restricted along the given ring map.
- [Finitely generated module](../../finitely-generated-module.md), applied over the target ring.
- [Ideal criterion for flatness of a module over a commutative ring](../../flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flatness-ideal-criterion.md), applied over the source ring.
- [The universal property of the tensor product of modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [Exact pair of maps and exact sequences of groups](../../../../Algebra/modules/exact-sequence-groups.md), for exactness on the underlying additive groups of modules.
- [Faithfully flat module](../../flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/faithfully-flat-module.md), for faithful flatness over $A$.

## Proof depends on

- [Faithfully flat module](../../flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/faithfully-flat-module.md), for the maximal-ideal fibre test: over the local ring $A$, a flat module is faithfully flat when $\mathfrak mM\ne M$.
- [Maximal ideal criteria for a homomorphism of commutative local semirings](../../../local-rings/local-rings-and-residue-fields/maximal-ideals-and-local-homomorphisms.md), for the containment $\mathfrak mB\subseteq\mathfrak n$ (condition 3).
- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md), for the residue fibres $M\otimes_A A/\mathfrak m$ and $M/\mathfrak nM$.
- [Local Nakayama: vanishing over the residue field](../local-nakayama.md), applied over $B$ to the finite $B$-module $M$.
- [Tensoring a module with a quotient of its base ring](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/quotient-ring.md), for the residue fibres over $A$ and $B$.
- [Quotient module](../../../../Algebra/modules/quotient-module.md), for the comparison from $M/\mathfrak m M$ onto $M/\mathfrak n M$.
- [Interchanging the two factors of a tensor product](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/symmetry.md), to interchange the residue field and the module in a tensor product.
- [Tensoring with the base semiring recovers the semimodule](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/base-ring-as-tensor-unit.md), to test a faithful tensor functor on the nonzero base module.

## Related results

- [Faithful flatness tested on nonzero modules](../../flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/faithful-flatness-and-nonzero-modules.md), for the test on all nonzero modules.

## Sources

- This equivalence is posed as an exercise in Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Exercise (10.19), p. 62; solution p. 193. See (10.18), p. 62, for the local homomorphism condition, and (9.4)–(9.5), p. 55, for the residue-field test and faithful flatness.
