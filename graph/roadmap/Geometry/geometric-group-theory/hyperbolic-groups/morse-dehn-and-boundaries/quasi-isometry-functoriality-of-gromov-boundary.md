# Quasi-isometry functoriality of the Gromov boundary

Every quasi-isometric embedding $f : X \to Y$ between proper Gromov-hyperbolic geodesic metric spaces induces a continuous topological embedding $\partial f : \partial X \to \partial Y$; if $f$ is a quasi-isometry, then $\partial f$ is a homeomorphism, so the topology of $\partial G$ is a quasi-isometry invariant of any word-hyperbolic group $G$.

**Theorem (Boundary extension of quasi-isometries).** Let $X$ and $Y$ be proper Gromov-hyperbolic geodesic metric spaces.

1. Every quasi-isometric embedding $f : X \to Y$ induces a well-defined continuous topological embedding $\partial f : \partial X \to \partial Y$ sending the class of a geodesic ray $\gamma$ to the unique class of a geodesic ray staying at bounded Hausdorff distance from the quasi-geodesic ray $f \circ \gamma$.
2. If $f_1, f_2 : X \to Y$ are quasi-isometric embeddings at bounded distance ($\sup_{x \in X} d_Y(f_1(x), f_2(x)) < \infty$), then $\partial f_1 = \partial f_2$. Moreover $\partial(\mathrm{id}_X) = \mathrm{id}_{\partial X}$ and $\partial(g \circ f) = \partial g \circ \partial f$ for composable quasi-isometric embeddings.
3. If $f : X \to Y$ is a quasi-isometry, then $\partial f : \partial X \to \partial Y$ is a homeomorphism (and when $X$ and $Y$ are visual — in particular, Cayley graphs of infinite word-hyperbolic groups — $\partial f$ is a quasi-symmetry with respect to visual metrics; Bonk–Schramm, Theorem 6.5).

**Corollary.** For any word-hyperbolic group $G$, the homeomorphism type of $\partial G$ is independent of the choice of finite generating set and is invariant under quasi-isometry. Moreover, the left-translation action of $G$ on $\operatorname{Cay}(G, S)$ extends continuously to an action of $G$ by homeomorphisms on the compactification $\operatorname{Cay}(G, S) \cup \partial G$.

## Depends on

- [Gromov boundary and visual metrics](gromov-boundary-and-visual-metric.md)
- [Gromov compactification and existence of visual metrics](existence-of-visual-metric-and-compactification.md)
- [Quasi-isometry](../../../metric-geometry/coarse-geometry/quasi-isometries/is-quasi-isometry.md)
- [Quasi-isometric embedding](../../../metric-geometry/coarse-geometry/quasi-isometries/is-quasi-isometric-embedding.md)
- [Word-hyperbolic groups](../is-hyperbolic.md)

## Proof depends on

- [Gromov compactification and existence of visual metrics](existence-of-visual-metric-and-compactification.md)
- [Morse lemma (stability of quasi-geodesics)](morse-lemma-stability-of-quasi-geodesics.md)
- [Quasi-isometry](../../../metric-geometry/coarse-geometry/quasi-isometries/is-quasi-isometry.md)

## Sources

- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter III.H, Theorem III.H.3.9.
- Mario Bonk and Oded Schramm, *Embeddings of Gromov hyperbolic spaces*, Geometric and Functional Analysis 10 (2000), 266–306, [DOI 10.1007/s000390050009](https://doi.org/10.1007/s000390050009), Section 6, Theorem 6.5.
- Ilya Kapovich and Nadia Benakli, *Boundaries of hyperbolic groups*, in *Combinatorial and Geometric Group Theory*, Contemporary Mathematics 296, American Mathematical Society, 2002, 39–93, [DOI 10.1090/conm/296/05068](https://doi.org/10.1090/conm/296/05068), Section 2.
