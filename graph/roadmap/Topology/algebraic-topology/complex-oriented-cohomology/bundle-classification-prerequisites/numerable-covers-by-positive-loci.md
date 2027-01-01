# Numerable covers by positive loci

Let $B$ be a compactly generated space. Fix a universe of compact Hausdorff test spaces. A subset of $B$ is closed exactly when its inverse image under every continuous map from such a test space is closed.

An open cover $\mathcal U$ of $B$ is **numerable** if there is a family of continuous functions $\phi_U\colon B\to[0,1]$, one for each member $U\in\mathcal U$, satisfying both conditions below. The interval has its usual topology.

1. For each $U\in\mathcal U$, the positive locus of $\phi_U$ is exactly $U$:

    $$
    \{b\in B:\phi_U(b)>0\}=U.
    $$

2. For every $b\in B$, the set $\mathcal U_b=\{U\in\mathcal U:b\in U\}$ is finite and

    $$
    \sum_{U\in\mathcal U_b}\phi_U(b)=1.
    $$

Finiteness is required at each point, not on a neighbourhood of it. The weights are indexed by the original cover, not a refinement. The empty cover is allowed on the empty space.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md)
- [Compact space](../../../topological-spaces/compact-space.md)
- [Hausdorff space](../../../general-topology/hausdorff-separation/hausdorff-space.md)
- [Final topology from compact Hausdorff test maps](../../../compactness/the-compactly-generated-topology/final-topology-from-compact-hausdorff-test-maps.md)
- [Continuous map](../../../topological-spaces/continuous-map.md)

## Proof depends on

None.

## Sources

- Haynes Miller, *Algebraic Topology II*, MIT OpenCourseWare 18.906, Spring 2020, [Chapter 1](https://ocw.mit.edu/courses/18-906-algebraic-topology-ii-spring-2020/resources/mit18_906s20_ch1/), Definitions 2.5–2.6 and pp. 6–7, §3 p. 11, Definitions 4.1 and 4.6 (not read; unverified).
