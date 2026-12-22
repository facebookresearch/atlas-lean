# Limits and colimits of topological spaces

For a diagram $F$ of topological spaces indexed by a category $J$, with spaces taken in a universe large enough to hold the objects of $J$, the limit cone has as apex the set of families $(u_j)$, with $u_j$ in $F(j)$, such that $F(f)(u_i)=u_j$ for every morphism $f:i\to j$, with the topology induced from the product topology, and the projections to the $F(j)$.

## Idea

Limits of spaces are computed on underlying sets and given the coarsest topology making the projections continuous; products and pullbacks are the familiar product topology and subspace of pairs. Dually, colimits are computed on underlying sets and given the finest topology making the coprojections continuous.

## Statements

- [The limit cone of a diagram of spaces (`TopCat.limitCone`)](the-limit-cone-of-a-diagram-of-spaces.md)

## In Mathlib

- [The categorical product of spaces is homeomorphic to their product with the product topology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/TopCat/Limits/Products.lean#L53 "TopCat.piIsoPi")
- [The pullback of two maps is the subspace of pairs with equal images](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/TopCat/Limits/Pullbacks.lean#L81 "TopCat.pullbackIsoProdSubtype")
- [The monoidal product of spaces acts on maps componentwise](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/TopCat/Monoidal.lean#L34 "TopCat.tensor_apply")
- [The topology of a colimit of spaces is the finest one making every coprojection continuous](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/TopCat/Limits/Basic.lean#L245 "TopCat.coinduced_of_isColimit")
