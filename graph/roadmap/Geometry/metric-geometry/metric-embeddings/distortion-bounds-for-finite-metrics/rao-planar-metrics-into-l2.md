# Rao: planar metrics embed into ℓ2 with distortion O(√log n)

Every metric on n terminals induced by a planar graph, and more generally by a graph excluding a fixed complete bipartite minor, embeds into Euclidean space with distortion of order the square root of log n.

**Theorem (Rao, 1999; terminal form by Krauthgamer, Lee, Mendel and Naor, 2005).** For metric spaces $(X, d_X)$ and $(Y, d_Y)$ with $|X| \ge 2$, an injective map $f : X \to Y$ has *distortion* $\sup_{x \ne y} \frac{d_Y(f(x), f(y))}{d_X(x, y)} \cdot \sup_{x \ne y} \frac{d_X(x, y)}{d_Y(f(x), f(y))}$, and $c_Y(X)$ denotes the least distortion of an embedding of $X$ into $Y$; by convention every map from a space with at most one point has distortion $1$. For every integer $r \ge 2$ there is a constant $C_r$, depending only on $r$, such that the following holds. Let $G = (V, E)$ be a finite graph with no $K_{r,r}$ minor and edge lengths $\ell : E \to [0, \infty)$, with weighted shortest-path distance $d_G$. Let $X \subseteq V$ be a set of $n \ge 2$ terminals lying in one connected component of $G$ and satisfying $d_G(x, y) > 0$ for all distinct $x, y \in X$, so that $(X, d_G)$ is a finite metric space. Then

$$
c_{\ell_2}(X, d_G) \le C_r \sqrt{\log n},
$$

where $n = |X|$ is the number of terminals (not $|V|$ and not the aspect ratio of $X$). In particular this holds for planar graphs, which have no $K_{3,3}$ minor; and since finite subsets of $\ell_2$ embed isometrically into some $\ell_1^N$, also $c_{\ell_1}(X, d_G) \le C_r \sqrt{\log n}$.

## Expansion

*Reductions.* Contracting the edges of length zero changes neither $d_G$ nor the absence of a $K_{r,r}$ minor (a minor of the contracted graph is a minor of $G$), and keeps the terminals distinct because they are at positive distance; vertices outside the component of $X$ are discarded. *Padded decompositions.* Running the Klein–Plotkin–Rao chopping with a uniformly random offset in each of its $r$ rounds gives, for every $\Delta > 0$, a random partition of $V$ into pieces of weak diameter at most $\Delta$ such that every vertex $x$ has its ball $B(x, \Delta/\alpha)$ inside its own piece with probability at least $1/2$, where $\alpha$ depends only on $r$: a ball of radius $\rho$ is cut in one round with probability at most $2\rho$ divided by the slab width. Restricted to $X$ this is a padded decomposition of $(X, d_G)$, because balls of $X$ are contained in balls of $G$.

*Embedding.* Rao builds, at each scale $\Delta = 2^j$, coordinates of the form $x \mapsto \sigma(P(x))\, d_G(x, V \setminus P(x))$ with independent random signs $\sigma$ on the pieces $P$, and combines the scales in $\ell_2$; padding with constant probability at every scale yields distortion of order the square root of the number of relevant scales. To bound the distortion by $\sqrt{\log n}$ in terms of the number of terminals for arbitrary aspect ratios, the measured descent theorem of Krauthgamer, Lee, Mendel and Naor weights the scales by the local growth of the counting measure on $X$ and proves that every $n$-point metric space with such padded decompositions (modulus $\alpha$) embeds into $\ell_2$ with distortion $O(\sqrt{\alpha \log n})$.

Key unstated prerequisites needed before this node is ready for formalization:

- Graph minors, closure under contraction, and the Klein–Plotkin–Rao decomposition of $K_{r,r}$-minor-free graphs
- Padded random partitions and their restriction to a subset of terminals
- Fréchet-type embeddings into $\ell_2$ with random signs per scale (Rao's construction)
- Measured descent: gluing scale-wise embeddings with a loss of $\sqrt{\log n}$ in the number of points

## Depends on

- [Bourgain's $O(\log n)$-distortion metric embedding into $\ell_2$](../bourgain-metric-embedding/bourgain-metric-embedding-l2.md)
- [Fréchet random-subset coordinate embedding](../bourgain-metric-embedding/frechet-random-subset-embedding.md)
- [Distortion of a metric embedding and the Euclidean dimension-reduction function](../../../../ComputerScience/randomized-algorithms/sketching-streaming-and-sublinear-algorithms/johnson-lindenstrauss-optimality-and-metric-embeddings/bi-lipschitz-distortion-of-metric-embeddings.md)
- [Klein–Plotkin–Rao decomposition of minor-free graphs](klein-plotkin-rao-excluded-minor-decomposition.md)
- [Graph minor relation](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/is-minor.md)

## Proof depends on

- [Bourgain's $O(\log n)$-distortion metric embedding into $\ell_2$](../bourgain-metric-embedding/bourgain-metric-embedding-l2.md)
- [Fréchet random-subset coordinate embedding](../bourgain-metric-embedding/frechet-random-subset-embedding.md)
- [Distortion of a metric embedding and the Euclidean dimension-reduction function](../../../../ComputerScience/randomized-algorithms/sketching-streaming-and-sublinear-algorithms/johnson-lindenstrauss-optimality-and-metric-embeddings/bi-lipschitz-distortion-of-metric-embeddings.md)
- [Klein–Plotkin–Rao decomposition of minor-free graphs](klein-plotkin-rao-excluded-minor-decomposition.md)
- [Graph minor relation](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/is-minor.md)

## Sources

- S. Rao, "Small distortion and volume preserving embeddings for planar and Euclidean metrics", *Proceedings of the 15th Annual Symposium on Computational Geometry* (SCG 1999), 300–306, [https://doi.org/10.1145/304893.304983](https://doi.org/10.1145/304893.304983) (main theorem on Euclidean embeddings of planar and excluded-minor graph metrics).
- R. Krauthgamer, J. R. Lee, M. Mendel and A. Naor, "Measured descent: a new embedding method for finite metrics", *Geometric and Functional Analysis* 15(4) (2005), 839–858, [https://doi.org/10.1007/s00039-005-0527-6](https://doi.org/10.1007/s00039-005-0527-6) (main theorem: distortion $O(\sqrt{\alpha_X \log n})$ for $n$-point metrics with modulus of decomposability $\alpha_X$, stated in the abstract).
