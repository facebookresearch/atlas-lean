# Continuous monoid homomorphisms

For monoids $A$ and $B$ equipped with topologies, a continuous monoid homomorphism is a continuous function $f:A\to B$ satisfying $f(1)=1$ and $f(xy)=f(x)f(y)$ for all $x,y\in A$. Neither topology is required to make multiplication continuous.

## Idea

One can study these maps as a subspace of the space of all continuous functions: forgetting the algebraic laws does not forget the function itself.

## Statements

- [Bundled continuous monoid homomorphisms (`ContinuousMonoidHom`)](bundled-continuous-monoid-homomorphisms.md)

## In Mathlib

- [Forgetting the homomorphism laws is a topological embedding into the compact-open function space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/CompactOpen.lean#L41 "ContinuousMonoidHom.isEmbedding_toContinuousMap")
