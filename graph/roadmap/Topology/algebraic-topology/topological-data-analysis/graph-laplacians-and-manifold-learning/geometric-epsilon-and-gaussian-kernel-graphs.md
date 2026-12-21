# Geometric epsilon-neighborhood and Gaussian kernel graphs on a submanifold

Given $n$ points sampled from a smooth probability density on a compact embedded Riemannian submanifold $M \subset \mathbb{R}^D$, a geometric kernel graph assigns symmetric nonnegative edge weights decaying with ambient Euclidean distance at bandwidth $\varepsilon > 0$.

Let $M \subset \mathbb{R}^D$ ($1 \le m \le D$) be a smooth, compact, connected $m$-dimensional Riemannian submanifold without boundary carrying the induced Riemannian metric $g$ and volume measure $d\mathrm{vol}_M$, and let $X_1, \dots, X_n \in M$ ($n \ge 2$) be independent samples drawn from a smooth strictly positive probability density $p \colon M \to (0, +\infty)$ with $\int_M p\,d\mathrm{vol}_M = 1$. Fix a bandwidth parameter $\varepsilon > 0$ and a measurable nonnegative radial kernel profile $\eta \colon [0, +\infty) \to [0, +\infty)$ with finite positive moments

$$m_0(\eta) = \int_{\mathbb{R}^m} \eta(\|z\|_2)\,dz > 0, \qquad m_2(\eta) = \int_{\mathbb{R}^m} z_1^2\, \eta(\|z\|_2)\,dz \in (0, +\infty).$$

The *geometric kernel graph* $G_{n, \varepsilon}$ on vertex set $\{1, \dots, n\}$ has symmetric edge weights

$$W_{ij} = \eta\!\left(\frac{\|X_i - X_j\|_2}{\varepsilon}\right) \qquad (1 \le i, j \le n).$$

Two canonical special cases are:

- the *$\varepsilon$-neighborhood graph*, with indicator profile $\eta(r) = \mathbf{1}_{[0, 1]}(r)$ (whose unweighted edge set is the [$\varepsilon$-neighbourhood graph](../simplicial-complexes-from-point-clouds/rips-graph.md));
- the *Gaussian kernel graph*, with profile $\eta(r) = \exp(-r^2 / 4)$, for which $W_{ij} = \exp(-\|X_i - X_j\|_2^2 / (4\varepsilon^2)) > 0$ for all pairs $(i, j)$ and $m_2(\eta) / m_0(\eta) = 2$.

## Depends on

- [The $\varepsilon$-neighbourhood graph](../simplicial-complexes-from-point-clouds/rips-graph.md)
- [Weighted Laplacian of a multigraph](../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/laplacian.md)

## Proof depends on

- [The $\varepsilon$-neighbourhood graph](../simplicial-complexes-from-point-clouds/rips-graph.md)

## Sources

- M. Belkin and P. Niyogi, [Towards a theoretical foundation for Laplacian-based manifold methods](https://doi.org/10.1016/j.jcss.2007.08.006), *Journal of Computer and System Sciences* 74 (2008), 1289–1308, §2.
- M. Hein, J.-Y. Audibert, and U. von Luxburg, [Graph Laplacians and their convergence on random neighborhood graphs](https://www.jmlr.org/papers/v8/hein07a.html), *Journal of Machine Learning Research* 8 (2007), 1325–1368, §2.
