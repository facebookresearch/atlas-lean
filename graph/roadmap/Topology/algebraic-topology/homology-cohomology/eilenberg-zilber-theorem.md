# Eilenberg-Zilber theorem: the singular chain complex of X × Y is chain homotopy equivalent to C(X) ⊗ C(Y)

For topological spaces $X$ and $Y$, with $X \times Y$ in the product topology, there are chain maps $\times\colon C_*(X) \otimes C_*(Y) \to C_*(X \times Y)$ and $\theta\colon C_*(X \times Y) \to C_*(X) \otimes C_*(Y)$ between the integral singular chain complexes, natural in $X$ and $Y$, such that in degree $0$ the map $\times$ sends $x \otimes y$ to the point $(x, y)$ and $\theta$ sends $(x,y)$ to $x \otimes y$. These maps are chain homotopy inverse to each other.

## Proof sketch

Use acyclic models on the category of pairs of spaces. The functor $(X, Y) \mapsto C_n(X \times Y)$ is free on the models $(\Delta^n, \Delta^n)$ (diagonal simplices), and $(X,Y) \mapsto (C(X) \otimes C(Y))_n$ is free on the models $(\Delta^p, \Delta^q)$, $p + q = n$. Both are acyclic on models: $\Delta^p \times \Delta^q$ is contractible, so its singular homology is $\mathbb{Z}$ in degree $0$ and zero otherwise, and the algebraic Künneth formula gives the same for $C(\Delta^p) \otimes C(\Delta^q)$. The acyclic models theorem then yields natural chain maps both ways extending the degree-$0$ maps determined by the augmentations on the point model, and shows that both composites are naturally chain homotopic to the identity.

## Depends on

- [Topological spaces](../../topological-spaces/topological-space.md)
- [The product topology](../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md) on $X \times Y$
- [The singular chain complex functor](singular-chain-complex-functor.md) with coefficients in $\mathbb{Z}$
- [The tensor product of chain complexes](../../../CategoryTheory/homological-algebra/complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/tensor-product-chain-complexes.md) over $\mathbb{Z}$
- [Natural transformations](../../../CategoryTheory/categories-and-functors/natural-transformation.md) between functors of two spaces
- [Chain homotopy equivalences](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/homotopy-category-of-complexes/chain-homotopy-equivalence.md)

## Proof depends on

- [The acyclic models theorem](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/acyclic-models-theorem.md)
- [The standard simplex](../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/the-standard-simplex/nonnegative-coordinates-with-unit-sum.md)
- [Continuity into a product in terms of the coordinate maps](../../topological-spaces/subspace-quotient-and-dependent-product-topologi/continuous-into-product-iff-coordinates.md)
- [A basis for a tensor product of free modules](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/basis.md)
- [Convexity of the standard simplex](../../../Geometry/convex-geometry/convex-spaces/the-standard-simplex/convex-range-weights.md)
- [Contractibility of nonempty convex sets](../../../Analysis/convex-analysis-and-variations/convex-cones-polars-and-convex-topology/contractibility-and-path-connectedness-of-convex/contraction-of-a-nonempty-convex-set.md)
- [A contractible space has trivial reduced singular homology](singular-homology/contractible-reduced-homology-vanishes.md)
- [The augmentation isomorphism on zeroth homology of a nonempty path-connected space](singular-homology/h0-path-connected.md)
- [The algebraic Künneth formula for complexes of free abelian groups](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/algebraic-kunneth-formula.md)

## Sources

- James R. Munkres, Elements of Algebraic Topology, Addison-Wesley, 1984.
