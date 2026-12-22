# Detecting freeness after a base change surjective on spectra

Let $A$ be a reduced commutative local ring with identity, with residue field $k$ and finitely many minimal prime ideals. Let $M$ be a finitely generated $A$-module. Suppose $B$ is a commutative $A$-algebra such that every prime ideal of $A$ is the contraction of a prime ideal of $B$. In other words, the map $\operatorname{Spec}(B)\to\operatorname{Spec}(A)$ is surjective.

For each integer $r\geq0$, the following are equivalent:

1. $M$ has an $A$-basis of $r$ elements.
2. $M\otimes_A B$ has a $B$-basis of $r$ elements.

Surjectivity is a condition on the map **of spectra**, not on the structure map $A\to B$. The algebra $B$ need not be flat or local, and the criterion does not require a chosen basis upstairs to descend.

## Depends on

- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md), for a local ring and the field obtained by quotienting by its maximal ideal.
- [Radical of an ideal](../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md), for reducedness: the radical of the zero ideal is zero.
- [Every element of a minimal prime ideal is a zero divisor](../../../local-rings/krull-dimension/minimal-prime-consists-of-zero-divisors.md), for prime ideals minimal under inclusion.
- [Finitely generated module](../../finitely-generated-module.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md), for a basis with a prescribed number of elements.
- [Linear maps out of an extension of scalars](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/extension-of-scalars.md), for the tensor product that extends scalars.
- [Reading route: core graduate commutative algebra](../../../ideals-and-constructions/core-commutative-algebra-reading-route.md), §1 for the prime spectrum.

## Proof depends on

- [A product basis for the tensor product of free modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/basis.md), for extension of a free basis and invariance of vector-space dimension under a field extension.
- [Freeness from the dimensions of the closed and generic fibers](closed-and-generic-fibers.md), to recover freeness of the original module at the specified rank.
- [Reassociating a tensor product of three modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/associativity.md), for comparison of fibers after successive tensor products.

## Expansion

Supply the residue-field embeddings at a prime and a prime above it, and the tensor cancellation isomorphism (14.15.1) used to compare dimensions over those fields. Only the local criterion (14.14) is needed downstairs.

## Related results

- [Base change preserves freeness at primes lying over the free locus](https://github.com/facebookresearch/atlas-lean/blob/d27be25cd5d4d6f70dc42667900776cc03e78c08/graph/roadmap/RingTheory/modules/free-locus-and-rank-of-a-module/free-locus-under-base-change-and-localization/base-change-inclusion.md), for ascent of the free locus without a converse.
- [Local case](../free-of-is-reduced-of-finrank-fiber-eq.md), for comparison with a test using every prime of the reduced local ring.

## Sources

- This result is posed as an exercise in Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (14.15) as stated on printed p. 87. The solution on p. 213 treats a more general semilocal problem; only the local exercise is stated here.
