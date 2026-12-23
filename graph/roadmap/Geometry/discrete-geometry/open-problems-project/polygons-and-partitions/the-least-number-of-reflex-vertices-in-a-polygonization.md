# The least number of reflex vertices in a polygonization

**Question as posed (TOPP 66).** For a planar point set admitting a simple polygon through exactly its points as vertices, minimize the number of interior angles greater than $\pi$ over such polygons. How large can that minimum be for an $n$-point set?

For a finite set $S\subset\mathbb R^2$, let $\mathcal P(S)$ be the set of simple polygons with vertex set $S$. Here $S$ may contain collinear triples. Consecutive closed edges must meet only at their shared endpoint, and nonconsecutive edges must be disjoint. A straight angle is allowed but does not count as reflex.

Write $\mu(P)$ for the number of reflex vertices of $P$. For each integer $n\ge 3$, the question asks for

$$
\max_{|S|=n,\ \mathcal P(S)\ne\varnothing}\;\min_{P\in\mathcal P(S)}\mu(P).
$$

## Depends on

- [Simple polygons](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md)
- [Reflex count of a closed polygon](../../../../NumberTheory/diophantine-equations/pell-quadratic-equations/sums-of-consecutive-squares/polygon-reflex-count.md)

## Proof depends on

The question does not assume an answer.

## Sources

- [The Open Problems Project, problem 66](https://topp.openproblem.net/p66).
