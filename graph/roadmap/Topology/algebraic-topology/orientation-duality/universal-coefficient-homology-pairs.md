# Universal coefficient theorem for homology of pairs

Let $(X, A)$ be a pair of topological spaces ($A$ a [subspace](../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md) of $X$), let $G$ be an [abelian group](../../../GroupTheory/group-basics/abelian-group.md), and let $n$ be an integer. Write $H_n(X, A)$ for the integral [relative singular homology](../homology-cohomology/singular-homology/relative-homology.md), $H_n(X, A; G)$ for [relative singular homology with coefficients](../homology-cohomology/singular-homology/relative-homology-with-coefficients.md) in $G$, $\otimes$ for the tensor product of abelian groups over $\mathbb{Z}$, and $\mathrm{Tor}(H, G)$ for the first homology $H_1(P_\bullet \otimes G)$ of a free resolution $P_\bullet$ of $H$ over $\mathbb{Z}$. Then for every integer $n$ there is a split short [exact sequence](../../../Algebra/modules/exact-sequence-groups.md)

$$
0 \to H_n(X, A) \otimes G \to H_n(X, A; G) \to \mathrm{Tor}(H_{n-1}(X, A), G) \to 0,
$$

where splitting means the middle group decomposes as a direct sum of the image of the left term and a section of the right term; the short exact sequence (though not in general the splitting) is natural with respect to continuous maps of pairs $(X, A) \to (Y, B)$.

## Depends on

- [Subspace topology](../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md)
- [Relative singular homology of a pair of spaces](../homology-cohomology/singular-homology/relative-homology.md)
- [Relative singular homology $H_n(X, A; G)$ of a pair of spaces with coefficients in an abelian group $G$: the homology of the chain complex $(C_n(X)/C_n(A)) \otimes G$](../homology-cohomology/singular-homology/relative-homology-with-coefficients.md)
- [Integer-graded relative singular homology](../../not-yet-classified/integer-grading/relative-singular-homology-int-functor.md)
- [Maps of pairs on relative homology](../homology-cohomology/singular-homology/relative-homology-induced-homomorphism.md)
- [Tensor product of modules](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-of-modules/formal-sums-of-bilinear-generators.md)
- [Free modules](../../../LinearAlgebra/bases-and-dimension/free-module.md) over $\mathbb Z$ and [homology of a chain complex](../../../CategoryTheory/homological-algebra/split-and-zero-differential-complexes/classes-of-concrete-module-cycles/homology-of-chain-complex.md): the terms and homology in the definition of $\mathrm{Tor}$.
- [Exact pair of maps and exact sequences of groups](../../../Algebra/modules/exact-sequence-groups.md)

## Proof depends on

- [Relative chains as a direct sum over simplices not in the subspace](../../not-yet-classified/excision/relative-singular-chain-complement-iso.md): a basis for the integral relative chains in each nonnegative degree.
- [Tensoring relative integral chains with $G$](../../not-yet-classified/tensor-coefficients/chain-iso.md): the chain isomorphism natural in maps of pairs.
- [Extension of relative chains by zero](../../not-yet-classified/integer-grading/relative-singular-chain-int-functor.md) and [comparison in nonnegative degrees](../../not-yet-classified/integer-grading/relative-singular-homology-nat-to-int-is.md).
- [Submodules of free modules over a principal ideal domain are free](../../../RingTheory/modules/submodules-of-projective-modules-over-a-principa/submodule-of-is-principal-ideal-ring.md): freeness of cycles and boundaries, without a finite rank assumption.
- [Lifting maps from a projective module through a surjection](../../../Algebra/modules/finite-presentations-of-modules/projective-lifting.md): sections of the boundary maps onto their images.
- [Two-term projective resolutions](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/projective-and-injective-resolutions/two-term-projective-resolutions/of-presentation.md): the presentation of homology by boundaries and cycles.
- [Lifts to projective resolutions](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/projective-and-injective-resolutions/resolution-comparison/lift-hom.md): chain maps over homomorphisms of the resolved groups.
- [Comparison of homology groups](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/projective-and-injective-resolutions/resolution-comparison/homology-comparison-iso.md) and [naturality for resolution lifts](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/projective-and-injective-resolutions/resolution-comparison/homology-comparison-iso-naturality.md): the canonical identification of $H_n(F\otimes G)$ for different free resolutions $F$ of the same group, independent of the lift of the identity (Hatcher, 2002, §3.A, Lemma 3A.2 and its proof, p. 263).
- [The universal property of the tensor product of modules](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [Right exactness of tensoring: equality of image and kernel](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/right-exactness.md)
- [Tensor products of surjective module maps are surjective](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/surjections.md)
- [Tensoring distributes over an indexed direct sum](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/direct-sums.md)
- [Short exact sequence of chain complexes of $R$-modules](../../../Algebra/modules/short-exact-sequence-chain-complexes.md)
- [Exactness of the six-term segments of the long exact homology sequence](../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md)
- [The homology extension between adjacent connecting maps](../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/the-homology-extension-between-adjacent-connecti/extension-functor.md): the natural short exact sequence with outer terms $\operatorname{coker}\delta_{n+1}$ and $\ker\delta_n$.

## Expansion

Let $C$ be a chain complex of free abelian groups with differential $d_n:C_n\to C_{n-1}$. Write $Z_n=\ker d_n$, $B_n=\operatorname{im}d_{n+1}$ and $i_n:B_n\hookrightarrow Z_n$ for the inclusion. The complexes $Z$ and $D$ have terms $Z_n$ and $B_{n-1}$, respectively, and zero differentials.

- Degreewise split exactness of $0\to Z\to C\xrightarrow{d}D\to 0$ before and after tensoring with $G$.
- The formula $\delta_n=i_{n-1}\otimes\mathrm{id}_G$ for the connecting map $B_{n-1}\otimes G\to Z_{n-1}\otimes G$ of the tensored sequence.
- A splitting of the resulting short exact sequence $0\to H_n(C)\otimes G\to H_n(C\otimes G)\to\mathrm{Tor}(H_{n-1}(C),G)\to 0$ (Hatcher, 2002, §3.A, pp. 261–262 and Theorem 3A.3 with proof, p. 264).
- Naturality of this sequence under chain maps $C\to C'$ between complexes of free abelian groups, with the outer terms identified with $\operatorname{coker}\delta_{n+1}$ and $\ker\delta_n$, respectively (stated without proof in Hatcher, 2002, §3.A, proof of Theorem 3A.3, p. 264).

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (online edition, file dated 2022-10-26, read in the [Internet Archive capture of 19 November 2026](https://web.archive.org/web/20261119151915/https://pi.math.cornell.edu/~hatcher/AT/AT.pdf) of the author's file; PDF SHA-256 `bebb3032bf9021b956da3bd070eb6c67dc662cf849be9cdf6679f677560e5618`), §3.A, Lemmas 3A.1–3A.2, Theorem 3A.3, and Corollary 3A.4, pp. 261–264.
