# Numerable covers and fibre bundles

Work in compactly generated spaces: a set is closed if its inverse image
under every continuous map from a compact Hausdorff space is closed.
Products and pullbacks are taken in this category.

An open cover $\mathcal U$ of $B$ is **numerable** if it admits a partition
of unity indexed by its members in the following sense. There are continuous
functions $\phi_U:B\to[0,1]$ with $\{b:\phi_U(b)>0\}=U$. Each $b$ belongs
to only finitely many members of the cover, and $\sum_{U\in\mathcal U}\phi_U(b)=1$.

A **numerable fibre bundle** is a continuous map $p:E\to B$ admitting
such a cover by trivializing sets: over each $U$ there is a homeomorphism
$p^{-1}(U)\cong U\times F_U$ over $U$ for some space $F_U$.

## Expansion

Separate the cover predicate, local product charts and the existence of
numerable trivializing covers. Specify pullbacks with the compactly
generated topology.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md)
- [Compact space](../../../topological-spaces/compact-space.md)
- [Hausdorff space](../../../general-topology/hausdorff-separation/hausdorff-space.md)
- [Final topology from compact Hausdorff test maps](../../../compactness/the-compactly-generated-topology/final-topology-from-compact-hausdorff-test-maps.md)
- [Continuous map](../../../topological-spaces/continuous-map.md)
- [Homeomorphism](../../../topological-spaces/homeomorphism.md)

## Proof depends on

None.

## Sources

- Haynes Miller, *Algebraic Topology II*, MIT OpenCourseWare 18.906, Spring 2020, [Chapter 1](https://ocw.mit.edu/courses/18-906-algebraic-topology-ii-spring-2020/resources/mit18_906s20_ch1/), Definitions 2.5–2.6 and pp. 6–7, §3 p. 11, Definitions 4.1 and 4.6.
