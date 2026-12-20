# Word-hyperbolicity is a quasi-isometry invariant

Let $G$ and $H$ be finitely generated groups with finite generating sets $S$ and $T$. If $H$ is word-hyperbolic and there is a quasi-isometric embedding $(G,d_S)\to(H,d_T)$, then $G$ is word-hyperbolic. In particular, if $G$ and $H$ are quasi-isometric, then $G$ is word-hyperbolic if and only if $H$ is.

## Depends on

- [Word-hyperbolic groups](is-hyperbolic.md)
- [Quasi-isometric embedding](../../../Geometry/metric-geometry/coarse-geometry/quasi-isometries/is-quasi-isometric-embedding.md)
- [Quasi-isometric finitely generated groups](../actions-and-coarse-geometry/quasi-isometric-groups/quasi-isometric-finitely-generated-groups.md)
- [Finitely generated group](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)

## Proof depends on

The prerequisites to separate are described under Expansion.

- [Hyperbolicity does not depend on the finite generating set](is-delta-hyperbolic-of-is-hyperbolic.md)
- [Geodesic triangles in a hyperbolic space are thin](../../metric-geometry/coarse-geometry/gromov-hyperbolic-spaces/triangles-thin-2.md)
- [Thin triangles imply hyperbolicity](../../metric-geometry/coarse-geometry/gromov-hyperbolic-spaces/is-delta-hyperbolic-of-triangles-thin.md)

## Expansion

Separate the stability of quasi-geodesics in hyperbolic geodesic spaces (Löh, Theorem 6.2.11), the quasi-isometry invariance of quasi-hyperbolicity (Löh, Proposition 6.2.9), the equivalence of quasi-hyperbolicity of a Cayley graph with hyperbolicity of its geometric realisation (Löh, Corollary 6.2.16), and the comparison with the word-metric definition of word-hyperbolicity used here; the metric-space steps belong with Gromov-hyperbolic spaces in Geometry.

- Define, for $c>0$ and $b\ge0$, a $(c,b)$-quasi-geodesic in a metric space $X$ as a $(c,b)$-quasi-isometric embedding of a closed interval into $X$ (Löh, 2022, Definition 4.3.4).
- Define $X$ to be a $(c,b)$-quasi-geodesic space if any two of its points are the start and end points of some $(c,b)$-quasi-geodesic (Löh, 2022, Definition 4.3.4).
- Define a triangle of three $(c,b)$-quasi-geodesics $\gamma_0,\gamma_1,\gamma_2$, each ending where the next one starts and $\gamma_2$ ending where $\gamma_0$ starts, to be $\delta$-slim if the image of each $\gamma_j$ lies within distance $\delta$ of the union of the images of the other two (Löh, 2022, Definition 6.2.5).
- Define $X$ to be quasi-hyperbolic if there are $c,b>0$ such that for all $c'\ge c$ and $b'\ge b$ there is $\delta\ge0$ for which $X$ is $(c',b')$-quasi-geodesic and all its $(c',b')$-quasi-geodesic triangles are $\delta$-slim (Löh, 2022, Definition 6.2.6).
- Prove that if $Y$ is quasi-hyperbolic, $X$ is quasi-geodesic and there is a quasi-isometric embedding $X\to Y$, then $X$ is quasi-hyperbolic (Löh, 2022, Proposition 6.2.9).
- Prove that for every finite generating set $S$ of $G$, the space $(G,d_S)$ is $(1,1)$-quasi-geodesic (stated without proof in Löh, 2022, Example 4.3.5).
- Prove that for all $\delta,b\ge0$ and $c>0$ there is $\Delta\ge0$ such that in a geodesic space with $\delta$-slim geodesic triangles, every $(c,b)$-quasi-geodesic and every geodesic with the same endpoints lie within distance $\Delta$ of each other (Löh, 2022, Theorem 6.2.11).
- Prove that a geodesic space has $\delta$-slim geodesic triangles for some $\delta$ if and only if it is quasi-hyperbolic (Löh, 2022, Theorem 6.2.10).
- Prove that a connected graph is quasi-hyperbolic in its path metric on vertices if and only if its geometric realisation has $\delta$-slim geodesic triangles for some $\delta$ (Löh, 2022, Corollary 6.2.16).
- Prove that $G$ is word-hyperbolic if and only if, for a finite generating set $S$, the geometric realisation of $\mathrm{Cay}(G,S)$ has $\delta$-slim geodesic triangles for some $\delta$ (not covered in Löh, 2022, §6.3).

## Background

- [Gromov $\delta$-hyperbolic space](../../../Geometry/metric-geometry/coarse-geometry/gromov-hyperbolic-spaces/is-delta-hyperbolic.md): the metric notion.

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Definition 6.3.1 and Proposition 6.3.2.
