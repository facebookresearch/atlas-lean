# Dirichlet forms for the unnormalized graph on a sampled manifold

Let $M\subset\mathbb R^N$ be a smooth compact connected submanifold without boundary, of dimension $m\ge 2$, with the induced metric, geodesic distance $d$, Riemannian volume $V$, injectivity radius $i_0$ and reach $R$. Let $K>0$ bound the absolute sectional curvature. Write $d\mu=p\,dV$ for a probability measure, where $p$ is Lipschitz with constant $L_p$ and $a^{-1}\le p\le a$ for $a\ge1$. For distinct sample points $X_1,\ldots,X_n$ write $\mu_n=n^{-1}\sum_i\delta_{X_i}$, $\|\cdot\|_n=\|\cdot\|_{L^2(\mu_n)}$ and $\|\cdot\|=\|\cdot\|_{L^2(\mu)}$.

Take a nonincreasing profile $\eta:[0,\infty)\to[0,\infty)$ vanishing outside $[0,1]$, Lipschitz on $[0,1]$, with $\eta(1/2)>0$ and $\int_{\mathbb R^m}\eta(|z|)\,dz=1$. Put $\sigma=\int_{\mathbb R^m} z_1^2\eta(|z|)\,dz$. For bandwidth $h>0$ use the ambient weights $W_{ij}=\eta(|X_i-X_j|/h)$. The graph and continuum quadratic forms on real functions are

$$
b_h(u)=\frac{\sum_{i,j=1}^n W_{ij}(u(X_i)-u(X_j))^2}{\sigma n^2h^{m+2}},\qquad
D(f)=\int_M |\nabla f|^2p^2\,dV,\quad f\in H^1(M).
$$

Write $A_h$ and $A$ for the operators associated to these forms in $L^2(\mu_n)$ and $L^2(\mu)$ respectively. Here $A_h=(2/\sigma)L^{\rm un}_{n,h}$ in the geometric graph convention. The domain of $A$ consists of $f\in H^1(M)$ for which $D(f,g)=\langle v,g\rangle_{L^2(\mu)}$ for some $v\in L^2(\mu)$ and all $g\in H^1(M)$, with $D(f,g)$ the polarized form; set $Af=v$. Denote the eigenvalues by $\lambda_k^h,\lambda_k$, respectively, in nondecreasing order with multiplicity, starting at index one.

## Depends on

- [Geometric epsilon-neighborhood and Gaussian kernel graphs on a submanifold](../geometric-epsilon-and-gaussian-kernel-graphs.md)
- [Unnormalized, random-walk, and symmetric normalized geometric graph Laplacians](../geometric-graph-laplacians.md)
- [Riemannian volume](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)
- [Sectional curvature](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/sectional-curvature.md)
- [Injectivity Radius](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/injectivity-radius.md)

## Proof depends on

None.

## Sources

- N. García Trillos, M. Gerlach, M. Hein and D. Slepčev, [*Error estimates for spectral convergence of the graph Laplacian on random geometric graphs toward the Laplace–Beltrami operator*](https://doi.org/10.1007/s10208-019-09436-w), Found. Comput. Math. 20 (2020), 827–887, [arXiv:1801.10108v1](https://arxiv.org/pdf/1801.10108v1#page=5), §§1.1–1.2.1, pp. 5–8, (1.2)–(1.8) and the unit vertex and continuum weights; §1.4, pp. 16–17, for indexing.
