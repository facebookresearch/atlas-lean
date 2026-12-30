# Maps from a Kan complex land in the core

Let $K$ be a Kan complex. Call an edge $e:x\to y$ of a simplicial set an [equivalence](../../not-yet-classified/quasicategorical-models/is-equivalence-edge.md) if there are an edge $g:y\to x$ and two $2$-simplices, one with the edges $e$, $g$ and the degenerate edge at $x$ (from $0$ to $1$, from $1$ to $2$ and from $0$ to $2$), the other with the edges $g$, $e$ and the degenerate edge at $y$. The [core](../../not-yet-classified/quasicategorical-models/core.md) of a simplicial set $X$ is the simplicial subset $\operatorname{core}(X)$ of the simplices all of whose edges are equivalences.

1. Every edge of $K$ is an equivalence, so $\operatorname{core}(K)=K$.
2. For every simplicial set $X$, every map $K\to X$ factors uniquely through the inclusion $\operatorname{core}(X)\subseteq X$. So composition with the inclusion is a bijection from the maps $K\to\operatorname{core}(X)$ onto the maps $K\to X$.
3. Every simplicial subset of $X$ that is a Kan complex is contained in $\operatorname{core}(X)$. If $X$ is a quasicategory, then $\operatorname{core}(X)$ [is a Kan complex](quasicategory-core-kan.md), so it is the largest simplicial subset of $X$ that is a Kan complex.

## Depends on

- [Kan complex](../kan-complex.md)
- [Quasicategory](../quasi-category.md)
- [Equivalence edge](../../not-yet-classified/quasicategorical-models/is-equivalence-edge.md)
- [Core of a simplicial set](../../not-yet-classified/quasicategorical-models/core.md) and its [simplices](../../not-yet-classified/quasicategorical-models/core-subcomplex.md)

## Proof depends on

- [Simplicial maps preserve equivalence edges](../../not-yet-classified/quasicategorical-models/map.md)
- [The core of a quasicategory is a Kan complex](quasicategory-core-kan.md), for the last statement

## Expansion

Compare the statement with the cited proposition, which concerns quasicategories. The proof fills one horn of dimension two and one of dimension three.

## Related topics

- [Functors from a Kan complex into the core of a quasicategory](../../../CategoryTheory/higher-categories/development-route/complete-segal-semantics/functors-from-kan-complexes-to-quasicategory-cores.md), the corresponding equality of simplicial sets of functors, for a quasicategory

## Sources

- Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT.pdf), Princeton University Press, 2009, Proposition 1.2.5.3 (not read; unverified), for the largest Kan complex in a quasicategory and its universal property.
- The statement for arbitrary simplicial sets $X$ and the proof are derived here.
