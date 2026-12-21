# Continuous multilinear maps

Let $R$ be a semiring, let $(M_i)_{i\in I}$ be a family of $R$-modules, and let $N$ be another $R$-module, all with topologies on their underlying additive commutative monoids. A continuous multilinear map $\prod_i M_i\to N$ is linear over $R$ in each argument separately with the others fixed and is jointly continuous for the product topology. The index set need not be finite. If $I$ is empty, the product is a single point and every constant map to $N$ is a continuous multilinear map. No compatibility of the module operations with the topologies is required to state the definition.

## Idea

Separate linearity is an algebraic test in one slot at a time. Joint continuity is stronger than testing continuity only along each slot: it controls simultaneous changes in the input tuple.

## Statements

- [Jointly continuous multilinear maps on a product (`ContinuousMultilinearMap`)](jointly-continuous-multilinear-maps-on-a-product.md)

## In Mathlib

The following results take the factors and target to be vector spaces over a normed field, each with a topology. The family of factors can be infinite.

- [Images of von Neumann bounded sets are bounded](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/Multilinear/Bounded.lean#L97 "Bornology.IsVonNBounded.image_multilinear") under a continuous multilinear map if scalar multiplication on the target is jointly continuous.
- [The topology of uniform convergence on von Neumann bounded sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/Multilinear/Topology.lean#L64 "ContinuousMultilinearMap.instTopologicalSpace") uses the uniformity of the target's additive topological group.
