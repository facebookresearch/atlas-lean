# Filtered colimits of flat modules are flat

Let $A$ be a commutative ring with identity, $J$ a small filtered category and $M$ a diagram of $A$-modules and $A$-linear maps indexed by $J$. If $M_j$ is flat over $A$ for every object $j$ of $J$, then the $A$-module $\operatorname{colim}_{j\in J} M_j$ is flat over $A$. The transition maps need not be injective.

## Depends on

- [Module over a semiring](../../../Algebra/modules/module.md)
- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)
- [The filtered category condition](../../../CategoryTheory/limits-and-colimits/filtered-diagrams/filtered-and-cofiltered-categories/the-filtered-category-condition.md)
- [Stage representatives for filtered colimits of modules](filtered-colimit-of-modules.md)
- [Ideal criterion for flatness of a module over a commutative ring](../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flatness-ideal-criterion.md)

## Proof depends on

- [The finite relation criterion for flatness](finite-relation-criterion.md)
- [Equality in a filtered colimit of sets](../../../CategoryTheory/examples-of-categories/the-category-of-sets/equality-in-a-filtered-colimit-of-sets/statement.md)

## Expansion

- Common-stage representatives for finite tuples in a filtered colimit.
- Detection of vanishing finite linear combinations at a later stage.

## Sources

- The statement for a filtered category is derived here. The reference for directed systems is [The Stacks Project Authors, *The Stacks Project*, revision `58aa52616ac4dd2abbe09658e4f090f126371076` (Algebra, Tag 05UT, directed colimits of flat modules)][stacks-project] (not read; unverified).

[stacks-project]: https://stacks.math.columbia.edu/tag/05UT
