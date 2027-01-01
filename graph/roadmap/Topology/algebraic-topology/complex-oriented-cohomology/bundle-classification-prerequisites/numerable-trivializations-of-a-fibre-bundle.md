# Numerable trivializations of a fibre bundle

Work in compactly generated spaces, with a fixed universe of compact Hausdorff test spaces. Give a product the final topology for all maps from these test spaces that are continuous for the ordinary product topology.

A continuous map $p\colon E\to B$ is a **numerable fibre bundle** if there exists a numerable open cover $\mathcal U$ of $B$ such that for every $U\in\mathcal U$ there is a compactly generated space $F_U$ and a homeomorphism

$$
h_U\colon p^{-1}(U)\longrightarrow U\times F_U,
\qquad \operatorname{pr}_1(h_U(e))=p(e)\quad(e\in p^{-1}(U)),
$$

where $\operatorname{pr}_1$ is projection onto $U$. The model fibre $F_U$ may depend on $U$. Neither nonempty fibres nor surjectivity of $p$ are required. The cover and the charts are not additional data of the map.

For a continuous map $f\colon X\to B$, the pullback is the projection

$$
X\times_B E=\{(x,e)\in X\times E:f(x)=p(e)\}\longrightarrow X,
\qquad (x,e)\longmapsto x.
$$

Give this set the compactly generated topology of the subspace of the ordinary product: use the final topology for the compact Hausdorff test maps continuous into that subspace.

## Depends on

- [Numerable covers by positive loci](numerable-covers-by-positive-loci.md)
- [Final topology from compact Hausdorff test maps](../../../compactness/the-compactly-generated-topology/final-topology-from-compact-hausdorff-test-maps.md)
- [Continuous map](../../../topological-spaces/continuous-map.md)
- [Homeomorphism](../../../topological-spaces/homeomorphism.md)
- [Product topology](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)

## Proof depends on

None.

## Sources

- Haynes Miller, *Algebraic Topology II*, MIT OpenCourseWare 18.906, Spring 2020, [Chapter 1](https://ocw.mit.edu/courses/18-906-algebraic-topology-ii-spring-2020/resources/mit18_906s20_ch1/), Definitions 2.5–2.6 and pp. 6–7, §3 p. 11, Definitions 4.1 and 4.6 (not read; unverified).
