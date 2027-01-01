# Finite representatives and vanishing in filtered module colimits

Let $A$ be a ring with identity and $J$ a small filtered category. Thus $J$ is
nonempty, two objects always map to a common object, and any two parallel
arrows become equal after postcomposition with a suitable arrow. Let $M$ be a
diagram of left $A$-modules and $A$-linear maps on $J$. Write
$L=\operatorname{colim}_{j\in J}M_j$ and let $u_j:M_j\to L$ be the structure maps.

For every integer $n\ge0$, each tuple $x_1,\ldots,x_n\in L$ has representatives
at a common stage: there is an object $j$ with elements $y_1,\ldots,y_n\in M_j$
such that $u_j(y_i)=x_i$ for all $i$. For the empty tuple any object suffices.

For any such object and representatives, let $m\ge0$ be an integer and let
$a_{bi}\in A$ for $1\le b\le m$ and $1\le i\le n$. The relations

$$
\sum_{i=1}^n a_{bi}x_i=0\quad(1\le b\le m)
$$

hold in $L$ if and only if there are an object $k$ and a single arrow
$f:j\to k$ such that

$$
\sum_{i=1}^n a_{bi}M(f)(y_i)=0\quad(1\le b\le m)
$$

in $M_k$. The same arrow must work for every row. Empty sums are zero, and
when $m=0$ the identity of $j$ suffices. The maps need not be injective.

## Depends on

- [Ring with identity](../../../Algebra/rings-and-fields/ring-with-identity.md)
- [Left module](../../../Algebra/modules/module.md) and [linear map](../../../Algebra/modules/linear-map.md)
- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)
- [The filtered category condition](../../../CategoryTheory/limits-and-colimits/filtered-diagrams/filtered-and-cofiltered-categories/the-filtered-category-condition.md)
- [Stage representatives for filtered colimits of modules](filtered-colimit-of-modules.md)

## Proof depends on

- [Equality in a filtered colimit of sets](../../../CategoryTheory/examples-of-categories/the-category-of-sets/equality-in-a-filtered-colimit-of-sets/statement.md)

## Expansion

Distinguish a common target for the representatives from a single arrow that
preserves all the required equalities.

## Sources

The simultaneous statement is derived here using the stage description of
filtered module colimits linked above.
