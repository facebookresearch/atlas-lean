# Nowhere-zero group flows on loopless multigraphs

Choose an order on the two endpoints of each edge of a finite loopless multigraph, and let $A$ be an additive abelian group. A flow is a function $f:E\to A$ satisfying, at every vertex $v$,

$$\sum_{e:\,\mathrm{first}(e)=v} f(e)-\sum_{e:\,\mathrm{second}(e)=v} f(e)=0.$$

It is **nowhere zero** if $f(e)\ne0$ for every edge object $e$. Parallel edges have separate coordinates in $f$ and separate summands in conservation. The group used for the eight-element flow in the cycle-double-cover construction is $\Gamma=(\mathbb Z/2\mathbb Z)^3$, with componentwise addition.

Reversing selected edge orientations and negating their labels gives a bijection on flows between the two orientations, restricting to a bijection on nowhere-zero flows. Indeed, the signed contribution of a reversed edge is unchanged at both endpoints, and negation preserves nonzero labels and is involutive.

## Depends on

- [Circuits and double covers of finite loopless multigraphs](loopless-multigraph-circuit-cover.md): the underlying multigraph model.

## Sources

- Z. Dvořák, B. Mohar, and R. Šámal, [*Exponentially Many Nowhere-Zero $\mathbb Z_3$-, $\mathbb Z_4$-, and $\mathbb Z_6$-Flows*](https://doi.org/10.1007/s00493-019-3882-x), *Combinatorica* 39(6) (2019), 1237–1253, §1 ([author version](https://arxiv.org/html/1708.09579v2#S1)): reversing an edge and changing the sign of its label preserves Kirchhoff's law.
