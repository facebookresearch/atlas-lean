# A finite restricted product has finite factors and finite support

Let $I$ be a set. For each $i\in I$ let $X_i$ be a set with a distinguished element $e_i$, and let

$$
R=\left\{x\in\prod_{i\in I} X_i : \{i\in I:x_i\ne e_i\}\text{ is finite}\right\}
$$

be the restricted product of the pointed sets $(X_i,e_i)$. If $R$ is finite, then every $X_i$ is
finite and $X_i=\{e_i\}$ for all but finitely many $i\in I$. When $I$ is empty, $R$ consists of
the empty tuple and both conclusions hold vacuously.

## Depends on

- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Support of an element of a restricted product](../../../../Topology/general-topology/restricted-products-of-topological-spaces/support-finset.md)

## Proof depends on

- [The range of a function on a finite type is finite](../../../../SetTheory/finite-sets/finiteness-of-subsets-and-ranges/finite-range.md)
- [The union of two finite sets is finite](../../../../SetTheory/finite-sets/finiteness-of-subsets-and-ranges/finite-union-product-finite.md)

## Sources

- The statement and its proof are derived here. Support is taken relative to the singleton
  $\{e_i\}$ in each coordinate.
