# Freeness from the dimensions of the closed and generic fibers

Let $A$ be a reduced commutative local ring with identity: its only nilpotent element is zero. Write $\mathfrak m$ for its maximal ideal and $k=A/\mathfrak m$ for its residue field. Assume that the set of minimal primes of $A$ is finite. For each such prime $\mathfrak p$, let $K(\mathfrak p)=\operatorname{Frac}(A/\mathfrak p)$, the field of fractions of the domain $A/\mathfrak p$.

Let $M$ be a finitely generated $A$-module and $r\geq 0$ an integer. Then $M$ has an $A$-basis of $r$ elements if and only if **both** of the following dimension tests hold:

- The closed fiber $M\otimes_A k$ has dimension $r$ over $k$.
- For every minimal prime $\mathfrak p$, the generic fiber $M\otimes_A K(\mathfrak p)$ has dimension $r$ over $K(\mathfrak p)$.

The rank $r$ is the same in every test. No dimension check at an intermediate prime is required, and flatness of $M$ is not assumed.

## Depends on

- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md), for a local ring and the field obtained by quotienting by its maximal ideal.
- [Radical of an ideal](../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md), for reducedness: the radical of the zero ideal is zero.
- [Every element of a minimal prime ideal is a zero divisor](../../../local-rings/krull-dimension/minimal-prime-consists-of-zero-divisors.md), for prime ideals minimal under inclusion.
- [Fraction classes of an integral domain form a field](../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md), for the field of fractions $K(\mathfrak p)$ of $A/\mathfrak p$.
- [Finitely generated module](../../finitely-generated-module.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md), for a basis with a prescribed number of elements.
- [Linear maps out of an extension of scalars](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/extension-of-scalars.md), for the tensor product that extends scalars.
- [Any two bases are indexed by sets of the same cardinality](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md), for the dimension of a fiber over its own field.

## Proof depends on

- [A product basis for the tensor product of free modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/basis.md), for extending a free basis to each fiber field.
- [Tensoring a module with a quotient of its base ring](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/quotient-ring.md), for the identification of the closed fiber with $M/\mathfrak mM$.
- [The minimum number of generators over a local ring](../../nakayama-and-finite-modules/generator-number.md), for a surjection from a free module with as many generators as the closed fiber has dimension.
- [Reading route: core graduate commutative algebra](../../../ideals-and-constructions/core-commutative-algebra-reading-route.md), §3 for exactness of localization.
- [Tensoring with a flat module preserves exactness](../../flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/tensor-with-a-flat-module-preserves-exactness.md), for the kernel sequence after tensoring with a minimal-prime localization.
- [Tensoring distributes over an indexed direct sum](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/direct-sums.md), for tensoring with the finite sum underlying a finite product of fields.

## Expansion

Supply the minimal-prime identifications $A_{\mathfrak p}\simeq K(\mathfrak p)$, the total quotient ring decomposition and the injection of the kernel of $A^r\to M$ into its localization, as used in the solution via (14.12)–(14.13).

## Related results

- [Local case](../free-of-is-reduced-of-finrank-fiber-eq.md), for a different hypothesis testing all prime fibers.
- [A common residue dimension gives a global basis over a semilocal ring](https://github.com/facebookresearch/atlas-lean/blob/16296e2dbf0d3669db68601d8530da5b2c267e23/graph/roadmap/RingTheory/modules/free-locus-and-rank-of-a-module/free-of-common-fiber-dimension.md), for a semilocal criterion that assumes the module is flat.
- [A reduced ring embeds into the fields at its minimal primes](https://github.com/facebookresearch/atlas-lean/blob/69cd36c8d822d26689935d89a26b938f99672b34/graph/roadmap/RingTheory/commutative-rings/minimal-primes-and-total-fractions/embedding.md), for the minimal-prime fields used to test the kernel.
- [The total ring of fractions as a product of minimal-prime localizations](https://github.com/facebookresearch/atlas-lean/blob/69cd36c8d822d26689935d89a26b938f99672b34/graph/roadmap/RingTheory/commutative-rings/minimal-primes-and-total-fractions/total-decomposition.md), for the product used in the proof, not an extra assumption on the module.

## Sources

- This result is posed as an exercise in Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (14.14), printed p. 87; solution p. 213.
