# Joint value, gradient, Hessian, and radial-derivative law of a mixed spherical field

At a point of the unit sphere, the value, spherical gradient, tangent ambient Hessian, and radial derivative of a mixed spherical Gaussian field have an explicit joint law.

Let $N\ge2$, and let $\xi(t)=\sum_{p\ge2}a_pt^p$ have nonnegative coefficients, with $a_p>0$ for at least one $p$, and radius of convergence $r>1$. Let $H_N$ be the centered smooth Gaussian field on

$$
B_{\sqrt r}:=\{\sigma\in\mathbb R^N:\|\sigma\|_2<\sqrt r\}
$$

with covariance

$$
\mathbb E[H_N(\sigma)H_N(\tau)]=N\xi(\sigma\cdot\tau).
$$

Write $\xi':=\xi'(1)$ and $\xi'':=\xi''(1)$. Fix $\sigma\in S^{N-1}$, choose an orthonormal basis $(e_i)_{i=1}^N$ with $e_N=\sigma$, and define

$$
\partial_rH_N(\sigma):=\sigma\cdot\nabla H_N(\sigma).
$$

For $n\ge1$ and $a>0$, $\operatorname{GOE}_n(a)$ denotes a symmetric $n\times n$ matrix whose entries on and above the diagonal are independent centered Gaussians with

$$
\operatorname{Var}(M_{ij})=\frac{1+\delta_{ij}}2a.
$$

**Lemma (Belius–Černý–Nakajima–Schmidt, 2022, Lemmas 3.2 and 6.1).**

1. The spherical gradient $\nabla_{\mathbb S}H_N(\sigma)$ is independent of

$$
\bigl(H_N(\sigma),\partial_rH_N(\sigma),\nabla^2H_N(\sigma)|_{T_\sigma S^{N-1}}\bigr),
$$

and the tangent ambient Hessian $\nabla^2H_N(\sigma)|_{T_\sigma S^{N-1}}$ is independent of $(H_N(\sigma),\partial_rH_N(\sigma))$.

2. In the basis $(e_i)_{i<N}$, the spherical-gradient coordinates are independent $\mathcal N(0,N\xi')$ random variables,

$$
\nabla^2H_N(\sigma)|_{T_\sigma S^{N-1}}
\stackrel d=
N\sqrt{2\xi''}\,M_{N-1},
\qquad
M_{N-1}\sim\operatorname{GOE}_{N-1}(N^{-1}),
$$

and

$$
\partial_rH_N(\sigma)\sim\mathcal N\bigl(0,N(\xi'+\xi'')\bigr).
$$

3. The remaining covariances are

$$
\mathbb E[H_N(\sigma)^2]=N\xi(1),
\qquad
\mathbb E[H_N(\sigma)\partial_rH_N(\sigma)]=N\xi'.
$$

Consequently, conditionally on $N^{-1}\partial_rH_N(\sigma)=x$,

$$
H_N(\sigma)\sim
\mathcal N\!\left(
N\frac{\xi'}{\xi'+\xi''}x,
N J^2
\right),
\qquad
J^2:=\xi(1)-\frac{(\xi')^2}{\xi'+\xi''}\ge0.
$$

For a pure monomial mixture, $J=0$ and this conditional law is a point mass.

## Depends on

- [Isotropic Gaussian random fields on the high-dimensional sphere](isotropic-gaussian-fields-on-the-sphere.md): covariance $N\xi$ and the radius-$\sqrt N$/unit-sphere rescaling
- [Riemannian gradient and Hessian on the sphere](riemannian-gradient-and-hessian-on-the-sphere.md): tangent gradient, tangent ambient Hessian, and radial derivative
- [Shifted GOE determinant as a mean eigenvalue density](shifted-goe-determinant-mean-density-identity.md): the same $\operatorname{GOE}_n(a)$ variance convention

## Proof depends on

- [Isotropic Gaussian random fields on the high-dimensional sphere](isotropic-gaussian-fields-on-the-sphere.md): differentiation of the covariance kernel $N\xi(\sigma\cdot\tau)$
- [Riemannian gradient and Hessian on the sphere](riemannian-gradient-and-hessian-on-the-sphere.md): decomposition into radial and tangent derivatives

## Sources

- D. Belius, J. Černý, S. Nakajima, and M. A. Schmidt, "Triviality of the Geometry of Mixed $p$-Spin Spherical Hamiltonians with External Field", *Journal of Statistical Physics* 186 (2022), article 12, Lemmas 3.2 and 6.1, equation (6.2), and Appendix B, [doi:10.1007/s10955-021-02855-6](https://doi.org/10.1007/s10955-021-02855-6).
- A. Auffinger and G. Ben Arous, "Complexity of random smooth functions on the high-dimensional sphere", *The Annals of Probability* 41 (2013), 4214–4247, Lemma 1, [doi:10.1214/13-AOP862](https://doi.org/10.1214/13-AOP862).
