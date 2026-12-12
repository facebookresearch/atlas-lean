# Convex hull property and nonexistence of closed minimal surfaces in Euclidean space

Every compact connected minimal surface in Euclidean space $\mathbb{R}^n$ lies inside the closed convex hull of its boundary. Consequently, no compact connected minimal surface without boundary can be immersed in $\mathbb{R}^n$.

Let $\Sigma$ be a compact, connected smooth surface ($2$-manifold) with boundary $\partial\Sigma$, and let $X : \Sigma \to \mathbb{R}^n$ ($n \ge 3$) be a smooth minimal immersion (each coordinate function $x_i \circ X$ is harmonic for the induced Laplace–Beltrami operator $\Delta_\Sigma$).

1. (**Convex hull property.**) $X(\Sigma)$ is contained in the closed convex hull $\overline{\operatorname{conv}}(X(\partial\Sigma))$ in $\mathbb{R}^n$.
2. (**Nonexistence of closed minimal immersions.**) If $\partial\Sigma = \varnothing$, no smooth minimal immersion $X : \Sigma \to \mathbb{R}^n$ exists.

Indeed, for every unit vector $v \in \mathbb{R}^n$, the height function $h_v(p) = \langle X(p), v \rangle$ satisfies $\Delta_\Sigma h_v = 0$, so by the strong maximum principle $h_v$ attains its maximum on $\partial\Sigma$ (or is constant when $\partial\Sigma = \varnothing$, contradicting that $X$ is an immersion).

## Depends on

- [Harmonic position in conformal parameters](../harmonic-position.md)
- [Laplace–Beltrami operator](../../../../../differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Convex set](../../../../../../convex-geometry/convex-set.md)

## Proof depends on

- [Harmonic position in conformal parameters](../harmonic-position.md)
- [Laplace–Beltrami operator](../../../../../differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Convex set](../../../../../../convex-geometry/convex-set.md)

## Sources

- T. H. Colding and W. P. Minicozzi II, [*A Course in Minimal Surfaces*](https://doi.org/10.1090/gsm/121), AMS GSM 121, 2011, Ch. 1, §2, Proposition 1.9 and Corollary 1.10, pp. 8–9.
- R. Osserman, *A Survey of Minimal Surfaces*, 2nd ed., Dover, 1986, §1, Lemma 1.2.
