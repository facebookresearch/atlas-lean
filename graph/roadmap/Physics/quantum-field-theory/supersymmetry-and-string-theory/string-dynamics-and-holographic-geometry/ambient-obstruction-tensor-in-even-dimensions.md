# Ambient obstruction tensor in even dimensions

**Theorem (Fefferman–Graham, equation (3.25) and Theorem 3.8).** Let $g$ be a smooth Riemannian metric on a manifold $M$ of even dimension $n=2m\ge 4$. Let $U$ be an open neighborhood of $M\times\{0\}$ in $M\times\mathbb R$, with $u$ the coordinate on $\mathbb R$. Choose a smooth family $k_u$ of Riemannian metrics on the slices of $U$, with $k_0=g$, so that the metric on $(0,\infty)\times U$ given by

$$
\widetilde g=2u\,dt^2+2t\,dt\,du+t^2k_u,
$$

where $t>0$ is the coordinate on the first factor, satisfies the even-dimensional ambient Ricci conditions: $\operatorname{Ric}(\widetilde g)=O(u^{m-1})$ along $u=0$, and the restriction of the smooth extension $S=u^{1-m}\operatorname{Ric}(\widetilde g)$ to the $M$ directions at fixed $t$ and $u=0$ has zero $g$-trace. Such a choice exists for every $g$ by the straight ambient construction in the proof of Theorem 4.5. The straight normal form ensures that the restriction of $S$ to the hypersurface $u=0$ annihilates $\partial_t$.

Let $\iota(p)=(1,p,0)$ for $p\in M$. Define the obstruction tensor by

$$
\mathcal O_g=2^{1-m}c_n\,\iota^*S,
\qquad c_n=(-1)^{m-1}\frac{2^{n-2}((m-1)!)^2}{n-2}.
$$

The tensor $\mathcal O_g$ is independent of the choice of $k_u$. It is trace-free and divergence-free with respect to $g$. For every smooth positive function $\Omega$ on $M$, it satisfies $\mathcal O_{\Omega^2g}=\Omega^{2-n}\mathcal O_g$. It vanishes if $g$ is conformal to an Einstein metric.

## Depends on

- [Ricci curvature](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/ricci.md)
- [Einstein metric](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/is-einstein.md)

## Sources

- C. Fefferman and C. R. Graham, *The Ambient Metric*, Annals of Mathematics Studies 178, Princeton University Press, 2012 ([arXiv:0710.0919v2](https://arxiv.org/abs/0710.0919v2)), Chapter 3, the construction preceding equation (3.25), equation (3.25), and Theorem 3.8; Chapter 4, equation (4.4) and the proof of Theorem 4.5 for the straight ambient normal form and its existence.
