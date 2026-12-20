# Unnormalized, random-walk, and symmetric normalized geometric graph Laplacians

For a geometric kernel graph on $n$ sample points with bandwidth $\varepsilon > 0$ on an $m$-dimensional submanifold, the unnormalized, random-walk, and symmetric normalized graph Laplacians are rescaled by $\varepsilon^{-2}$ (and $n^{-1} \varepsilon^{-m}$ for unnormalized) to admit continuum differential-operator limits.

Let $G_{n, \varepsilon}$ be a [geometric kernel graph](geometric-epsilon-and-gaussian-kernel-graphs.md) on $X_1, \dots, X_n \in M \subset \mathbb{R}^D$ ($\dim M = m$) with symmetric weights $W_{ij} \ge 0$ and vertex degrees $d_i = \sum_{j=1}^n W_{ij}$ (assumed strictly positive, which holds automatically when $W_{ii} = \eta(0) > 0$, as for the Gaussian kernel and closed $\varepsilon$-ball kernel). Put $D = \operatorname{diag}(d_1, \dots, d_n)$. For a function $f \colon M \to \mathbb{R}$ evaluated at the sample points as $f_i = f(X_i)$, define the three rescaled positive semidefinite graph Laplacians:

- *Unnormalized geometric Laplacian:*

$$(L_{n, \varepsilon}^{\mathrm{un}} f)(X_i) = \frac{1}{n\, \varepsilon^{m+2}} \sum_{j=1}^n W_{ij}\bigl(f(X_i) - f(X_j)\bigr).$$

- *Random-walk geometric Laplacian:*

$$(L_{n, \varepsilon}^{\mathrm{rw}} f)(X_i) = \frac{1}{\varepsilon^2}\left(f(X_i) - \frac{1}{d_i} \sum_{j=1}^n W_{ij} f(X_j)\right).$$

- *Symmetric normalized geometric Laplacian:*

$$(L_{n, \varepsilon}^{\mathrm{sym}} f)(X_i) = \frac{1}{\varepsilon^2}\left(f(X_i) - \sum_{j=1}^n \frac{W_{ij}}{\sqrt{d_i d_j}} f(X_j)\right).$$

Up to the positive scaling factors, these coincide with the [weighted Laplacian](../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/laplacian.md), the [random-walk Laplacian](../../../../GraphTheory/algebraic-graph-theory/graph-spectra/laplacian-scores-of-weighted-graph-signals/random-walk.md), and the [normalized Laplacian](../../../../GraphTheory/algebraic-graph-theory/graph-spectra/laplacian-scores-of-weighted-graph-signals/normalized.md). All three are positive semidefinite (in the $\ell^2$, $D$-weighted $\ell^2$, and $\ell^2$ inner products respectively); $L_{n, \varepsilon}^{\mathrm{un}}$ and $L_{n, \varepsilon}^{\mathrm{rw}}$ annihilate $\mathbf{1}$, while $L_{n, \varepsilon}^{\mathrm{sym}}$ annihilates $D^{1/2}\mathbf{1}$.

## Depends on

- [Geometric epsilon-neighborhood and Gaussian kernel graphs on a submanifold](geometric-epsilon-and-gaussian-kernel-graphs.md)
- [Weighted Laplacian of a multigraph](../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/laplacian.md)
- [Random Walk](../../../../GraphTheory/algebraic-graph-theory/graph-spectra/laplacian-scores-of-weighted-graph-signals/random-walk.md)
- [Normalized](../../../../GraphTheory/algebraic-graph-theory/graph-spectra/laplacian-scores-of-weighted-graph-signals/normalized.md)

## Proof depends on

- [The Laplacian of nonnegative weights is positive semidefinite](../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/pos-semidef-laplacian.md)

## Sources

- M. Hein, J.-Y. Audibert, and U. von Luxburg, [Graph Laplacians and their convergence on random neighborhood graphs](https://www.jmlr.org/papers/v8/hein07a.html), *Journal of Machine Learning Research* 8 (2007), 1325–1368, §2.1.
- R. R. Coifman and S. Lafon, [Diffusion maps](https://doi.org/10.1016/j.acha.2006.04.006), *Applied and Computational Harmonic Analysis* 21 (2006), 5–30, §2–§3.
