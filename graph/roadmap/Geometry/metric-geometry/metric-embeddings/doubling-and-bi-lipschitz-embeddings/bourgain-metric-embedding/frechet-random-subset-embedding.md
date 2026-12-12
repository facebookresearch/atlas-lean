# Fréchet random-subset coordinate embedding

Given a finite metric space $(X, d)$ and a family of subsets $S_1, \dots, S_m \subseteq X$, the Fréchet embedding maps each point $x$ to its scaled vector of distances to the subsets, automatically yielding a $1$-Lipschitz map into $\ell_2^m$.

Let $(X, d)$ be a finite metric space with $|X| = n \ge 2$, and let $\mathcal{S} = (S_1, \dots, S_m)$ be a finite tuple of subsets of $X$ ($m \ge 1$). For any subset $S \subseteq X$, define $d(x, S) = \min_{y \in S} d(x, y)$ when $S$ is nonempty and $d(x, \emptyset) = 0$.

The normalized Fréchet embedding $\Phi_{\mathcal{S}} : X \to \ell_2^m$ associated with $\mathcal{S}$ is defined by

$$\Phi_{\mathcal{S}}(x) = \frac{1}{\sqrt{m}} \bigl( d(x, S_1), d(x, S_2), \dots, d(x, S_m) \bigr), \qquad x \in X.$$

Because $|d(x, S_j) - d(y, S_j)| \le d(x, y)$ for every $S_j \subseteq X$ (by the triangle inequality when $S_j$ is nonempty and trivially when $S_j = \emptyset$), $\Phi_{\mathcal{S}}$ is automatically $1$-Lipschitz into $\ell_2^m$: $\|\Phi_{\mathcal{S}}(x) - \Phi_{\mathcal{S}}(y)\|_2 \le d(x, y)$ for all $x, y \in X$. In Bourgain's probabilistic construction, set $L = \lfloor \log_2 n \rfloor$, pick a repetition count $R \ge 1$ (e.g., $R = \lceil C \log n \rceil$), set $m = L R$, and sample subsets $S_{k, r} \subseteq X$ ($1 \le k \le L$, $1 \le r \le R$) independently by including each $z \in X$ in $S_{k, r}$ independently with probability $2^{-k}$.

*Formalization note.* The Lean defines the map only: it requires $n \ge 2$ points and $m \ge 1$ subsets, and does not state that $\Phi_{\mathcal{S}}$ is $1$-Lipschitz or describe Bourgain's random choice of the subsets.

## Remarks

For the related $L^1$ bi-Lipschitz distortion parameter of a metric space, see [L1 distortion of a metric space](../c1.md).

## Sources

- J. Bourgain, *On Lipschitz embedding of finite metric spaces in Hilbert space*, Israel J. Math. 52(1–2) (1985), 46–52, [DOI: 10.1007/bf02776078](https://doi.org/10.1007/bf02776078).
- J. Matoušek, *Lectures on Discrete Geometry*, Springer GTM 212 (2002), Ch. 15, §15.7, [DOI: 10.1007/978-1-4613-0039-7](https://doi.org/10.1007/978-1-4613-0039-7).
