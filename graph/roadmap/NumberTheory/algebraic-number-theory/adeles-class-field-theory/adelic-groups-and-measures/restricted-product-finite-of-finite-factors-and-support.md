# A restricted product with finite factors and finite support is finite

Let $I$ be a set. For each $i\in I$ let $X_i$ be a set with a distinguished element $e_i$, and let

$$
R=\left\{x\in\prod_{i\in I} X_i : \{i\in I:x_i\ne e_i\}\text{ is finite}\right\}
$$

be the restricted product of the pointed sets $(X_i,e_i)$. Suppose that every $X_i$ is finite and
that the set $S=\{i\in I:X_i\ne\{e_i\}\}$ is finite. Then $R$ is finite (indeed, restricting
tuples to $S$ yields a bijection between $R$ and $\prod_{i\in S} X_i$). When $S$ is empty,
including when $I$ is empty, $R$ consists solely of the basepoint tuple $(e_i)_{i\in I}$.

## Depends on

- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Support of an element of a restricted product](../../../../Topology/general-topology/restricted-products-of-topological-spaces/support-finset.md)

## Proof depends on

- [The Cartesian product of two finite sets is finite](../../../../SetTheory/finite-sets/cartesian-products-of-finite-families/finite-product-finite.md)

## Sources

- The statement and its proof are derived here. Support is taken relative to the singleton
  $\{e_i\}$ in each coordinate.
