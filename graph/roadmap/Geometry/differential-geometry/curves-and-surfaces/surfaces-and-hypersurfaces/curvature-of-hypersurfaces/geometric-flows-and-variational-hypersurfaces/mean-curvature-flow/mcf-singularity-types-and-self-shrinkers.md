# Type I and Type II singularities and self-shrinkers of MCF

A finite-time singularity of mean curvature flow at time $T$ is Type I if $\sup_{M_t}|A|^2 \le C/(T - t)$ and Type II otherwise, and a self-shrinker is a smooth immersed hypersurface $\Sigma^n \subset \mathbb{R}^{n+1}$ satisfying $H = \frac{1}{2}\langle x, \nu \rangle$ whose homothetic rescaling $\sqrt{-t}\,\Sigma$ solves mean curvature flow.

Let $M_t = F(M^n, t) \subset \mathbb{R}^{n+1}$ ($n \ge 1$) be a maximal smooth compact solution of mean curvature flow on $[0, T)$ with finite maximal existence time $T < \infty$. Because $\partial_t |A|^2 \le \Delta |A|^2 + 2|A|^4$, the maximum principle forces the universal lower bound $\sup_{M_t} |A|^2 \ge \frac{1}{2(T - t)}$ for all $t \in [0, T)$.

1. (**Type I and Type II singularities.**) The finite-time singularity at $T$ is **Type I** if there exists a constant $C \in [\frac{1}{2}, \infty)$ such that

$$\sup_{M_t} |A|^2 \le \frac{C}{T - t} \qquad \text{for all } t \in [0, T),$$

and **Type II** if $\limsup_{t \to T^-} (T - t)\sup_{M_t} |A|^2 = +\infty$.

2. (**Self-shrinkers.**) A smooth immersed hypersurface $\Sigma^n \subset \mathbb{R}^{n+1}$ is a **self-shrinker** if $M_t = \sqrt{-t}\,\Sigma$ ($t < 0$) solves mean curvature flow; equivalently,

$$\mathbf{H} + \frac{x^\perp}{2} = 0 \qquad \Longleftrightarrow \qquad H = \frac{\langle x, \nu \rangle}{2}.$$

Canonical self-shrinkers include flat hyperplanes through the origin $\mathbb{R}^n$, the round sphere $S^n(\sqrt{2n})$, generalized shrinking cylinders $S^k(\sqrt{2k}) \times \mathbb{R}^{n-k}$ ($1 \le k \le n - 1$), and Angenent's embedded self-shrinking torus $S^1 \times S^{n-1} \subset \mathbb{R}^{n+1}$ ($n \ge 2$).

By Huisken's Type-I blow-up theorem (1990), parabolic rescalings around a Type I singularity subconverge to a nontrivial self-shrinker; moreover, by Huisken (1993) and Colding–Minicozzi (2012), every complete smoothly embedded self-shrinker with $H \ge 0$ and polynomial volume growth is a hyperplane through the origin, the round sphere $S^n(\sqrt{2n})$, or a generalized cylinder $S^k(\sqrt{2k}) \times \mathbb{R}^{n-k}$.

## Depends on

- [Mean curvature flow of hypersurfaces](mean-curvature-flow-of-hypersurfaces.md)
- [Short-time existence and uniqueness of MCF](short-time-existence-and-uniqueness-of-mcf.md)
- [Evolution of metric, mean curvature, and second fundamental form along MCF](mcf-curvature-evolution.md)
- [Huisken's backward-heat-kernel monotonicity formula for MCF](huisken-monotonicity-formula.md)

## Proof depends on

- [Evolution of metric, mean curvature, and second fundamental form along MCF](mcf-curvature-evolution.md)
- [Huisken's backward-heat-kernel monotonicity formula for MCF](huisken-monotonicity-formula.md)

## Sources

- G. Huisken, [*Asymptotic behavior for singularities of the mean curvature flow*](https://doi.org/10.4310/jdg/1214444099), J. Differential Geom. 31 (1990), 285–299, §§1–3.
- G. Huisken, [*Local and global behaviour of hypersurfaces moving by mean curvature*](https://doi.org/10.1090/pspum/054.1/1216584), Proc. Sympos. Pure Math. 54, Part 1, AMS, 1993, 175–191, Theorem 4.1.
- S. B. Angenent, [*Shrinking doughnuts*](https://doi.org/10.1007/978-1-4612-0393-3_2), in *Nonlinear Diffusion Equations and Their Equilibrium States, 3*, Birkhäuser, 1992, 21–38, Theorem 1.
- T. H. Colding and W. P. Minicozzi II, [*Generic mean curvature flow I; generic singularities*](https://doi.org/10.4007/annals.2012.175.2.7), Ann. of Math. (2) 175 (2012), 755–833, Theorem 0.17.
