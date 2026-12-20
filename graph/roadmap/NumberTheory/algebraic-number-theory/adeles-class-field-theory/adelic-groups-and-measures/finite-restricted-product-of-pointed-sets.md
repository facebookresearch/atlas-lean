# Finiteness of a restricted product of pointed sets

Let $I$ be a set. For each $i\in I$ let $X_i$ be a set with a distinguished element $e_i$.
The restricted product of these pointed sets is

$$
R=\left\{x\in\prod_{i\in I} X_i : \{i\in I:x_i\ne e_i\}\text{ is finite}\right\}.
$$

Then $R$ is finite if and only if every $X_i$ is finite and $X_i=\{e_i\}$ for all but
finitely many $i$. When $I$ is empty, $R$ consists of the empty tuple.

## Expansion

Distinguish finiteness of the individual coordinate ranges from finiteness of the union
of all supports. For the converse, identify the product on the indices with more than one
possible value.

## Depends on

- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Support of an element of a restricted product](../../../../Topology/general-topology/restricted-products-of-topological-spaces/support-finset.md)

## Proof depends on

- [The range of a function on a finite type is finite](../../../../SetTheory/finite-sets/finiteness-of-subsets-and-ranges/finite-range.md)
- [The union of two finite sets is finite](../../../../SetTheory/finite-sets/finiteness-of-subsets-and-ranges/finite-union-product-finite.md)
- [The Cartesian product of two finite sets is finite](../../../../SetTheory/finite-sets/cartesian-products-of-finite-families/finite-product-finite.md)

## Sources

The criterion is derived here. Support is taken relative to the singleton $\{e_i\}$ in
each coordinate.
