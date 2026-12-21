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
- [Exact pair of maps and exact sequences of groups](../../../Algebra/modules/exact-sequence-groups.md)

## Proof depends on

- [The universal property of the tensor product of modules](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [Right exactness of tensoring: equality of image and kernel](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/right-exactness.md)
- [Tensor products of surjective module maps are surjective](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/surjections.md)
- [Tensoring distributes over an indexed direct sum](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/direct-sums.md)
- [Short exact sequence of chain complexes of $R$-modules](../../../Algebra/modules/short-exact-sequence-chain-complexes.md)
- [Exactness of the six-term segments of the long exact homology sequence](../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md)

## Expansion

- Prove that the groups $H_n(F \otimes G)$ do not depend on the chosen free resolution $F$ of the abelian group $H$: a chain map between two free resolutions of $H$ lifting the identity induces, for each $n$, an isomorphism $H_n(F \otimes G) \to H_n(F' \otimes G)$ that does not depend on the chain map (Hatcher, 2002, §3.A, Lemma 3A.2 and its proof, p. 263).
- Prove that for a chain complex $C$ of free abelian groups, the split [short exact sequence of chain complexes](../../../Algebra/modules/short-exact-sequence-chain-complexes.md) $0 \to Z \to C \to B \to 0$ stays split exact after tensoring with $G$ (using [Tensoring distributes over an indexed direct sum](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/direct-sums.md)), and its [long exact homology sequence](../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md) breaks into split short exact sequences $0 \to H_n(C) \otimes G \to H_n(C; G) \to \mathrm{Tor}(H_{n-1}(C), G) \to 0$ via [Right exactness of tensoring: equality of image and kernel](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/right-exactness.md) and [Tensor products of surjective module maps are surjective](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/surjections.md) (Hatcher, 2002, §3.A, pp. 261–262 and Theorem 3A.3 with proof, p. 264).
- Prove that these short exact sequences for chain complexes of free abelian groups are natural with respect to chain maps $C \to C'$ (stated without proof in Hatcher, 2002, §3.A, proof of Theorem 3A.3, p. 264).

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (online edition, file dated 2022-10-26, read in the [Internet Archive capture of 19 November 2026](https://web.archive.org/web/20261119151915/https://pi.math.cornell.edu/~hatcher/AT/AT.pdf) of the author's file; PDF SHA-256 `bebb3032bf9021b956da3bd070eb6c67dc662cf849be9cdf6679f677560e5618`), §3.A, Lemmas 3A.1–3A.2, Theorem 3A.3, and Corollary 3A.4, pp. 261–264.
