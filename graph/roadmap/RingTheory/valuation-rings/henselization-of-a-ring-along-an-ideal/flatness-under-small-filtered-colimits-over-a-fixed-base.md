# Flatness under small filtered colimits over a fixed base

Let $A$ be a commutative ring with identity and $J$ a small filtered category.
In particular, $J$ is nonempty, every two objects have a common target and
parallel arrows can be made equal by postcomposition. Let $M$ be a functor
from $J$ to $A$-modules, with $A$-linear transition maps.

If every $M_j$ is flat over $A$, then the colimit

$$
L=\operatorname{colim}_{j\in J}M_j
$$

in $A$-modules is flat over $A$. That is, for every injective $A$-linear map
$g:N\to P$ the map

$$
g\otimes 1_L:N\otimes_A L\longrightarrow P\otimes_A L
$$

is injective. No transition map is required to be injective. The conclusion
also holds when $L=0$.

## Depends on

- [Ring with identity](../../../Algebra/rings-and-fields/ring-with-identity.md), here commutative
- [Module](../../../Algebra/modules/module.md) and [linear map](../../../Algebra/modules/linear-map.md)
- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)
- [The filtered category condition](../../../CategoryTheory/limits-and-colimits/filtered-diagrams/filtered-and-cofiltered-categories/the-filtered-category-condition.md)
- [Stage representatives for filtered colimits of modules](filtered-colimit-of-modules.md)
- [Tensor product of modules](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [Tensor product of linear maps](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-of-modules/tensor-product-of-semilinear-maps.md)
- [Flatness of a module and the ideal criterion](../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flatness-ideal-criterion.md)

## Proof depends on

- [Finite representatives and vanishing in filtered module colimits](finite-representatives-and-vanishing-in-filtered-module-colimits.md)
- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Tensoring with the base ring](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/base-ring-as-tensor-unit.md)

## Expansion

Use the ideal criterion for arbitrary ideals, including the zero and unit ideals.
Distinguish injectivity after tensoring an ideal inclusion from injectivity of a
transition map.

## Sources

The result for a small filtered category is derived here. For directed systems
only: [The Stacks Project Authors, *The Stacks Project*, revision `58aa52616ac4dd2abbe09658e4f090f126371076` (Algebra, Tag 05UT, directed colimits of flat modules)][stacks-project] (not read; unverified).

[stacks-project]: https://stacks.math.columbia.edu/tag/05UT
