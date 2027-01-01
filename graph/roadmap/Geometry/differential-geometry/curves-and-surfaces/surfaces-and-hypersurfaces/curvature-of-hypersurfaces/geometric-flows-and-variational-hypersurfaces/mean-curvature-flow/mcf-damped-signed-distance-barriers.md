# Damped signed-distance barriers for smooth mean curvature flow

**Lemma (from Evans–Spruck, proof of Theorem 6.1).** Let $n\ge1$ and let $\Sigma_t=\partial U_t$ be a smooth classical mean curvature flow of compact connected embedded hypersurfaces in $\mathbb R^{n+1}$, where at every time of the smooth existence interval $U_t$ is a bounded open set with smooth embedded boundary $\Sigma_t$. Fix $[0,t_0]$ within the smooth existence interval. Let $d(x,t)$ be the signed distance to $\Sigma_t$, negative in $U_t$ and positive outside. There are $\delta,\lambda>0$ such that for every $a>0$, the function $b(x,t)=ae^{-\lambda t}|d(x,t)|$ is a smooth subsolution on each of the two open tubes $0<d<\delta$ and $-\delta<d<0$, with $0<t<t_0$, of the regularized equation

$$\partial_t b\le\Delta_x b-\frac{(D_x b)^{\mathsf T}(D_x^2 b)D_x b}{|D_x b|^2+\varepsilon^2}\qquad(\varepsilon>0).$$

Here $D_x$, $D_x^2$, and $\Delta_x$ are the spatial gradient, Hessian, and Laplacian. In a sufficiently small tube, the signed-distance calculation gives $|\partial_t d-\Delta_x d|\le C|d|$ for a finite constant $C$. On either side $b$ is a time-dependent multiple of $d$ or $-d$, so choosing $\lambda>C$ gives $\partial_t b-\Delta_x b\le0$. Since $|D_xd|=1$ in the tube, $D_x^2d\,D_xd=0$ there. The regularization term therefore vanishes for $b$ on both sides, and the same barrier works for every $\varepsilon>0$.

## Depends on

- [Mean curvature flow of hypersurfaces](mean-curvature-flow-equation.md)

## Sources

- L. C. Evans and J. Spruck, [*Motion of level sets by mean curvature. I*](https://doi.org/10.4310/jdg/1214446559), J. Differential Geom. 33 (1991), 635–681, Theorem 6.1, proof steps 1–2, equations (6.1)–(6.7), pp. 662–663, and the opposite-side barrier (6.14), p. 664.
