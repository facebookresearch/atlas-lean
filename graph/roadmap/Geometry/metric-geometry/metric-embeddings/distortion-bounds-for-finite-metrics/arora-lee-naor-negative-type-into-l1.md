# Arora–Lee–Naor embedding of negative-type metrics into ℓ1

Every n-point metric of negative type embeds into Euclidean space, and hence into l1, with distortion of order the square root of log n times log log n, giving a polynomial-time approximation of the same order for sparsest cut with general demands.

**Theorem (Arora, Lee and Naor, 2008).** For metric spaces $(X, d_X)$ and $(Y, d_Y)$ with $|X| \ge 2$, an injective map $f : X \to Y$ has *distortion* $\sup_{x \ne y} \frac{d_Y(f(x), f(y))}{d_X(x, y)} \cdot \sup_{x \ne y} \frac{d_X(x, y)}{d_Y(f(x), f(y))}$, and $c_Y(X)$ denotes the least distortion of an embedding of $X$ into $Y$; by convention every map from a space with at most one point has distortion $1$. A metric $d$ on a finite set $X$ is *of negative type* if there is a map $f : X \to \ell_2$ with $d(x, y) = \|f(x) - f(y)\|_2^2$ for all $x, y$. Logarithms are natural. There is an absolute constant $C$ such that every metric space $(X, d)$ of negative type with $n \ge 3$ points satisfies

$$
c_{\ell_2}(X, d) \le C \sqrt{\log n}\, \log\log n
$$

(for $n \le 2$ the distortion is $1$). Every finite subset of $\ell_2$ embeds isometrically into $\ell_1^N$ for some finite $N$ (through the isometric embedding of $\ell_2$ into $L_1$ and the finite-dimensional representation of finite subsets of $L_1$), so also $c_{\ell_1}(X, d) \le C \sqrt{\log n}\, \log\log n$. The Euclidean bound is tight up to the $\log\log n$ factor.

Consequently, consider sparsest cut with general demands: given a graph $G = (V, E)$ with $|V| = n \ge 3$, capacities $\mathrm{cap} : E \to [0, \infty)$ and demands $D : \binom{V}{2} \to [0, \infty)$ not all zero, minimize $\Phi(S) = \mathrm{cap}(E(S, V \setminus S)) / D(S, V \setminus S)$ over the sets $\emptyset \ne S \subsetneq V$ with $D(S, V \setminus S) > 0$ (such sets exist, e.g. $S = \{u\}$ for a pair $\{u, v\}$ with $D(u, v) > 0$). There is a randomized polynomial-time algorithm that, with probability at least $1/2$, outputs such a set $S$ with $\Phi(S) \le C \sqrt{\log n}\, \log\log n \cdot \min_{S'} \Phi(S')$, by solving the Goemans–Linial semidefinite relaxation and rounding its negative-type solution through the embedding. If the demands are supported on pairs inside a set of $k \ge 3$ vertices, the factor improves to $C \sqrt{\log k}\, \log\log k$.

## Expansion

The Arora–Rao–Vazirani structure theorem gives, for negative-type metrics, large well-separated subsets at every scale: for a set of diameter $\Delta$ in which many pairs are at distance of order $\Delta$, there are subsets $A, B$ of linear size with $d(A, B) \ge \Delta/O(\sqrt{\log n})$. Arora, Lee and Naor turn this into random partitions at each scale whose padding is controlled through the ARV theorem (in a quantitative form due to Lee), and glue the scale-wise maps by the measured descent technique of Krauthgamer, Lee, Mendel and Naor, which loses only a factor $\log\log n$ instead of the number of scales. The $\ell_1$ bound follows from the isometric embedding of finite subsets of $\ell_2$ into $\ell_1$, and the rounding follows the Linial–London–Rabinovich paradigm: an $\ell_1$ embedding of the SDP metric is a nonnegative combination of cut metrics, one of which has sparsity at most the distortion times the SDP value.

Key unstated prerequisites needed before this node is ready for formalization:

- Negative-type metrics and the Goemans–Linial semidefinite relaxation of sparsest cut
- The Arora–Rao–Vazirani structure theorem for negative-type metrics
- Measured descent and the gluing of scale-wise embeddings
- Isometric embedding of finite subsets of $\ell_2$ into $\ell_1^N$ and the cut-cone representation of $\ell_1$ metrics

## Depends on

- [Negative-type metrics and the Goemans–Linial SDP relaxation](../../../../Combinatorics/polytopes-simplicial-complexes/lift-and-project-and-rounding-paradigms/negative-type-metric-and-goemans-linial-sdp.md)
- [Arora–Rao–Vazirani structure theorem for negative-type metrics](../../../../Combinatorics/polytopes-simplicial-complexes/lift-and-project-and-rounding-paradigms/arv-structure-theorem-for-negative-type-metrics.md)
- [L1 distortion of a metric space](../doubling-and-bi-lipschitz-embeddings/c1.md)

## Proof depends on

- [Negative-type metrics and the Goemans–Linial SDP relaxation](../../../../Combinatorics/polytopes-simplicial-complexes/lift-and-project-and-rounding-paradigms/negative-type-metric-and-goemans-linial-sdp.md)
- [Arora–Rao–Vazirani structure theorem for negative-type metrics](../../../../Combinatorics/polytopes-simplicial-complexes/lift-and-project-and-rounding-paradigms/arv-structure-theorem-for-negative-type-metrics.md)
- [L1 distortion of a metric space](../doubling-and-bi-lipschitz-embeddings/c1.md)

## Sources

- S. Arora, J. R. Lee and A. Naor, "Euclidean distortion and the sparsest cut", *Journal of the American Mathematical Society* 21(1) (2008), 1–21, [https://doi.org/10.1090/s0894-0347-07-00573-5](https://doi.org/10.1090/s0894-0347-07-00573-5) (main theorems, stated in the abstract).
