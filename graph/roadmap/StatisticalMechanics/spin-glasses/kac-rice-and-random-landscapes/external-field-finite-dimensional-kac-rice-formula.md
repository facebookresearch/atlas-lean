# Exact finite-dimensional Kac–Rice formula with an external field

The critical points of a mixed spherical Hamiltonian with a deterministic external field admit an exact finite-dimensional Kac–Rice integral over their latitude and radial derivative.

Let $N \ge 2$, let $S^{N-1} := \{\sigma \in \mathbb{R}^N : \|\sigma\|_2 = 1\}$, and let

$$
\xi(t) = \sum_{p \ge 2} a_p t^p, \qquad a_p \ge 0,
$$

have radius of convergence $r>1$ and at least one positive coefficient. Write $\xi' := \xi'(1)$ and $\xi'' := \xi''(1)$, so $\xi'' \ge \xi' > 0$. Let $H_N$ be the centered smooth Gaussian field on the open ball

$$
B_{\sqrt r}:=\{\sigma\in\mathbb R^N:\|\sigma\|_2<\sqrt r\}
$$

with covariance

$$
\mathbb{E}[H_N(\sigma)H_N(\tau)] = N\xi(\sigma \cdot \tau).
$$

For $\sigma\in S^{N-1}$, define its radial derivative by

$$
\partial_rH_N(\sigma):=\sigma\cdot\nabla H_N(\sigma).
$$

The restriction to $S^{N-1}$ is the unit-sphere normalization of the radius-$\sqrt{N}$ field under $\sigma \mapsto \sqrt{N}\sigma$. Fix $\mathbf{u}_N \in S^{N-1}$ and $h \ge 0$, and set

$$
H_N^h(\sigma) := H_N(\sigma) + Nh\,\mathbf{u}_N \cdot \sigma.
$$

For measurable sets $\Gamma \subseteq [-1,1]$ and $R,E \subseteq \mathbb{R}$, let

$$
\mathcal{N}_N(\Gamma,R,E)
:= \bigl|\bigl\{\sigma \in S^{N-1} :
\nabla_{\mathbb S}H_N^h(\sigma)=0,
\ \sigma\cdot\mathbf{u}_N\in\Gamma,
\ N^{-1}\partial_r H_N(\sigma)\in R,
\ N^{-1}H_N^h(\sigma)\in E
\bigr\}\bigr|.
$$

For $\gamma \in (-1,1)$ and $x \in \mathbb{R}$, define

$$
G(x,\gamma)
:= \frac12\log(1-\gamma^2)
 + \frac{h^2\gamma^2}{2\xi'}
 - \frac{x^2}{2(\xi'+\xi'')}
 + \frac{(x+h\gamma)^2}{4\xi''},
$$

and, for any $\sigma$ with $\sigma\cdot\mathbf{u}_N=\gamma$,

$$
p_{x,\gamma}(E)
:= \mathbb{P}\!\left(
N^{-1}H_N^h(\sigma)\in E
\ \middle|\
N^{-1}\partial_rH_N(\sigma)=x
\right).
$$

Let $\rho_N$ be the mean empirical spectral density of $\operatorname{GOE}_N(N^{-1})$, normalized to have limiting support $[-\sqrt{2},\sqrt{2}]$.

**Proposition (Belius–Černý–Nakajima–Schmidt, 2022, Proposition 3.1).** For every such $N$, $\Gamma$, $R$, and $E$,

$$
\begin{aligned}
\mathbb{E}[\mathcal{N}_N(\Gamma,R,E)]
={}& e^{-Nh^2/(2\xi')}
\left(\frac{\xi''}{\xi'}\right)^{(N-1)/2}
\frac{2N}{\sqrt{\pi(\xi'+\xi'')}}
\frac{\Gamma(N/2)}{\Gamma((N-1)/2)} \\
&\quad\times
\int_{\Gamma}\!\int_R
\frac{e^{NG(x,\gamma)}}{(1-\gamma^2)^{3/2}}
\rho_N\!\left(\frac{x+h\gamma}{\sqrt{2\xi''}}\right)
 p_{x,\gamma}(E)\,dx\,d\gamma.
\end{aligned}
$$

In particular, the total number of critical points is $\mathcal{N}_N:=\mathcal{N}_N([-1,1],\mathbb{R},\mathbb{R})$.

## Depends on

- [Isotropic Gaussian random fields on the high-dimensional sphere](isotropic-gaussian-fields-on-the-sphere.md): mixed spherical field and covariance $N\xi$
- [Riemannian gradient and Hessian on the sphere](riemannian-gradient-and-hessian-on-the-sphere.md): spherical gradient, Hessian, and radial derivative
- [Joint value, gradient, Hessian, and radial-derivative law of a mixed spherical field](mixed-spherical-field-joint-derivative-law.md): joint Gaussian derivative law of $H_N$
- [Marked Kac–Rice formula for critical points on compact manifolds](marked-kac-rice-formula-for-critical-points.md): conditional determinant integral with latitude, radial-derivative, and energy restrictions
- [Semicircle logarithmic potential and GOE extreme-eigenvalue rate function](goe-determinant-representation-and-semicircle-potential.md): normalized GOE and mean spectral density $\rho_N$
- [Shifted GOE determinant as a mean eigenvalue density](shifted-goe-determinant-mean-density-identity.md): exact expected absolute-determinant identity used to evaluate the conditional Hessian

## Proof depends on

- [Marked Kac–Rice formula for critical points on compact manifolds](marked-kac-rice-formula-for-critical-points.md): Kac–Rice applied after slicing the sphere by $\gamma=\sigma\cdot\mathbf{u}_N$ and marking radial derivative and energy
- [Joint value, gradient, Hessian, and radial-derivative law of a mixed spherical field](mixed-spherical-field-joint-derivative-law.md): independence, gradient density, shifted-GOE tangent Hessian, and radial-derivative density
- [Riemannian gradient and Hessian on the sphere](riemannian-gradient-and-hessian-on-the-sphere.md): the shifted spherical Hessian $\nabla^2_{\mathbb S}H_N^h=\nabla^2H_N|_{\mathbb S}-(\partial_rH_N+Nh\gamma)I$
- [Shifted GOE determinant as a mean eigenvalue density](shifted-goe-determinant-mean-density-identity.md): reduction of the expected shifted-GOE determinant to $\rho_N$

## Sources

- D. Belius, J. Černý, S. Nakajima, and M. A. Schmidt, "Triviality of the Geometry of Mixed $p$-Spin Spherical Hamiltonians with External Field", *Journal of Statistical Physics* 186 (2022), article 12, Proposition 3.1 and equations (3.1)–(3.3), [doi:10.1007/s10955-021-02855-6](https://doi.org/10.1007/s10955-021-02855-6).
