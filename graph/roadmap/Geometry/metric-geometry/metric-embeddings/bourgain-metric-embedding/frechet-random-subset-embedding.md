# Fréchet random-subset coordinate embedding

Given a finite metric space $(X, d)$ and a family of subsets $S_1, \dots, S_m \subseteq X$, the Fréchet embedding maps each point $x$ to its scaled vector of distances to the subsets in $\ell_2^m$.

Let $(X, d)$ be a finite metric space with $|X| = n \ge 2$, and let $\mathcal{S} = (S_1, \dots, S_m)$ be a finite tuple of subsets of $X$ ($m \ge 1$). For any subset $S \subseteq X$, define $d(x, S) = \min_{y \in S} d(x, y)$ when $S$ is nonempty and $d(x, \emptyset) = 0$.

The normalized Fréchet embedding $\Phi_{\mathcal{S}} : X \to \ell_2^m$ associated with $\mathcal{S}$ is defined by

$$\Phi_{\mathcal{S}}(x) = \frac{1}{\sqrt{m}} \bigl( d(x, S_1), d(x, S_2), \dots, d(x, S_m) \bigr), \qquad x \in X.$$

## Remarks

For the related $L^1$ bi-Lipschitz distortion parameter of a metric space, see [L1 distortion of a metric space](../doubling-and-bi-lipschitz-embeddings/c1.md).

## Sources

- J. Bourgain, *On Lipschitz embedding of finite metric spaces in Hilbert space*, Israel J. Math. 52(1–2) (1985), 46–52, [DOI: 10.1007/bf02776078](https://doi.org/10.1007/bf02776078).
- J. Matoušek, *Lectures on Discrete Geometry*, Springer GTM 212 (2002), Ch. 15, §15.7, [DOI: 10.1007/978-1-4613-0039-7](https://doi.org/10.1007/978-1-4613-0039-7).
