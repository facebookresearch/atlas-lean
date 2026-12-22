# Smooth maps on products and sums

Let $M,N$ and $Q$ be topological spaces with atlases of charts, each with a specified model with corners from its chart space into a normed vector space over a nontrivially normed field $k$. Let $n$ be a nonnegative integer, $\infty$ (smooth regularity) or $\omega$ (analytic regularity). Equip $N\times Q$ with its product chart structure and product model. For any $f:M\to N\times Q$, the map $f$ is $C^n$ if and only if both coordinate maps $\pi_1\circ f:M\to N$ and $\pi_2\circ f:M\to Q$ are $C^n$ for their respective models.

## Idea

A map into a product has a component in each factor. The criterion tests these components separately.
The reverse implication is the pairing rule: two $C^n$ maps with the same source give a $C^n$ map into the product.

## Statements

- [Testing both components of a map into a product](testing-both-components-of-a-map-into-a-product.md)
- [Componentwise regularity for finite families](componentwise-regularity-for-finite-families.md)
- [A regular map defined separately on two summands](a-regular-map-defined-separately-on-two-summands.md) — maps out of a disjoint union are assembled from maps on its summands, just as maps into a product are assembled from their components.

## Background

- [Smooth map between manifolds](../smooth-map-between-manifolds/README.md)

## Sources

- Mathlib, [`contMDiff_prod_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ContMDiff/Constructions.lean#L206 "contMDiff_prod_iff").
