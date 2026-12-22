# Acyclic Serre rings from finiteness conditions

Each of the following classes $\mathcal C$ of abelian groups is an acyclic Serre ring:

- all finite abelian groups;
- all finitely generated abelian groups;
- for any fixed prime $p$, the finite abelian groups whose orders are not divisible by $p$.

This means that $\mathcal C$ contains the zero group and is closed under subgroups, quotients and extensions, and that it satisfies both of the following conditions:

1. If $A,B\in\mathcal C$, then $A\otimes_{\mathbb Z}B$ and $\operatorname{Tor}^{\mathbb Z}_1(A,B)$ belong to $\mathcal C$.
2. If $A\in\mathcal C$ and $X$ is an Eilenberg–MacLane space $K(A,1)$, then $H_q(X;\mathbb Z)\in\mathcal C$ for every integer $q\ge 1$.

## Expansion

Separate the algebraic closure checks from the homology assertion. For the latter, isolate the circle model for $K(\mathbb Z,1)$ and the reduction to cyclic factors by the Künneth formula.

## Depends on

- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Finitely generated group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Serre classes of objects](../../../../CategoryTheory/additive-and-abelian-categories/subobjects-images-and-serre-subcategories/serre-classes-of-objects/statement.md)
- [Abelian groups as integer modules](../../../../Algebra/not-yet-classified/int-equivalence.md)
- [Tensor product of modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-of-modules/formal-sums-of-bilinear-generators.md)
- [Tor by deriving the second tensor factor](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/tor-by-deriving-the-second-tensor-factor/statement.md)
- [Eilenberg–MacLane space](../../homotopy-theory/is-eilenberg-maclane-space.md)
- [Singular homology functor](../../homology-cohomology/singular-homology-functor.md)

## Proof depends on

- [Structure of finitely generated abelian groups](../../../../GroupTheory/abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-free-prod-direct-sum-invariant-fac.md)
- [Integral homology of the classifying space of a finite cyclic group](finite-cyclic-classifying-space-homology.md)
- [Fundamental group of the circle](../../homotopy-theory/homotopy-groups-of-spheres/pi1-circle-mul-equiv-int.md)
- [Homology groups of spheres](../../homology-cohomology/singular-homology/homology-of-spheres.md)
- [Homotopy groups of a product](../../homotopy-theory/homotopy-groups-of-spheres/homotopy-group-of-product.md)
- [Weak homotopy equivalences induce homology isomorphisms](../../homology-cohomology/singular-homology/weak-equivalence-homology-isomorphism.md)
- [Zeroth homology of a nonempty path-connected space](../../homology-cohomology/singular-homology/h0-path-connected.md)
- [Eilenberg–Zilber theorem](../../homology-cohomology/eilenberg-zilber-theorem.md)
- [Algebraic Künneth formula](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/algebraic-kunneth-formula.md)

## Sources

- Haynes Miller, [*Lectures on Algebraic Topology*](https://math.mit.edu/~hrm/papers/lectures-905-906.pdf), MIT lecture notes, August 27, 2021, Lecture 68, Definition 68.1 and Examples 68.2, 68.4–68.5, pp. 234–235, and the verification of acyclicity on pp. 236–237; Lecture 51, p. 168, for the circle model.
