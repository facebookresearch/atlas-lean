# Separated realizations of large formulas in flat graphs

Let $G$ be a flat simple undirected graph with vertex set $E$. Let
$\psi(\bar x,\bar y)$ be a first-order graph formula with two blocks of $n\ge 1$
variables each, large in $G$.

There are a simple undirected graph $H$ with vertex set $F\supseteq E$ that
contains $G$ as an induced subgraph, an automorphism $h$ of $H$ and tuples
$\bar a,\bar b\in F^n$ such that

- $h$ fixes $E$ pointwise and sends $\bar a$ to $\bar b$ coordinate by coordinate;
- $d_E(\bar a,\bar b)=+\infty$ in $H$: after deleting $E$, no path joins a
  coordinate of one tuple to a coordinate of the other;
- $H\models\psi(\bar a,\bar b)$.

The extension may be $G$ itself, and the tuples may coincide.

## Depends on

- [Flat graphs](flat-graph.md)
- [Large formulas in a graph](large-formulas-in-graphs.md)
- [Distance between tuples after deleting a vertex set](distance-after-vertex-deletion.md)

## Proof depends on

- [Separation of tuples in a flat graph](separated-tuples-in-a-flat-graph.md)
- [Compactness theorem for first-order logic](../../../../Logic/model-theory/compactness-theorem-for-first-order-logic.md)
- [Inverse of a partial elementary map](../../../../Logic/model-theory/categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/symm.md)
- [Tarski–Vaught elementary chain theorem](../../../../Logic/model-theory/categoricity-and-stability/elementary-chains-and-their-unions/to-elementary-embedding.md)
- [Directed union of elementary relations](../../../../Logic/model-theory/categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/i-union.md)
- [Isomorphism from a total surjective elementary relation](../../../../Logic/model-theory/categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/exists-equiv.md)
- [Infinite Ramsey theorem](../../../../Combinatorics/ramsey-theory/structural-ramsey/infinite-ramsey-theorem.md)

## Sources

- K.-P. Podewski and M. Ziegler, [*Stable graphs*](https://doi.org/10.4064/fm-100-2-101-107), Fundamenta Mathematicae 100 (1978), 101–107, Theorem 7, pp. 105–106, with the tuples in the extension as constructed on p. 106.
