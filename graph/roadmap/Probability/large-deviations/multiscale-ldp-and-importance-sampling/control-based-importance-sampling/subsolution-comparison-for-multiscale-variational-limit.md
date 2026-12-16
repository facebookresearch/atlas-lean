# Subsolution comparison for the multiscale variational limit

Fix $T > 0$, $d \ge 1$, $t \in [0, T]$ and $x \in \mathbb{R}^d$. Let $r : \mathbb{R}^d \to \mathbb{R}^d$ and $q : \mathbb{R}^d \to \mathbb{R}^{d \times d}$ be the effective drift and diffusion, with $q(x)$ symmetric positive definite for each $x$. Let $h : \mathbb{R}^d \to \mathbb{R}$ be bounded and continuous, and let $\bar{U} \in C^{1,2}([0, T] \times \mathbb{R}^d)$ with uniformly bounded first and second spatial derivatives satisfy the subsolution inequality $\partial_t \bar{U}(s, x) + r(x) \cdot \nabla_x \bar{U}(s, x) - \frac{1}{2}\langle \nabla_x \bar{U}(s, x), q(x)\nabla_x \bar{U}(s, x) \rangle \ge 0$ for all $(s, x) \in [0, T] \times \mathbb{R}^d$, and $\bar{U}(T, x) \le h(x)$ for all $x \in \mathbb{R}^d$. Let $\sigma$ be the diffusion coefficient and $\bar{u}$ the control of the controlled multiscale diffusion, and let $\chi$ be the cell corrector and $\mu(dy|x)$ the invariant measure of the fast process. Define $\bar{r}$ with $I$ the $d \times d$ identity by

$$
\bar{r}(s, x) := r(x) - \int_{\mathbb{T}^d}\left(I + \frac{\partial\chi}{\partial y}(x, y)\right)\sigma(x, y)\bar{u}(s, x, y)\mu(dy|x).
$$

For absolutely continuous $\phi : [t, T] \to \mathbb{R}^d$ with $\phi(t) = x$, define

$$
S_{tT}(\phi) := \frac{1}{2}\int_t^T \Vert \dot{\phi}(s) - r(\phi(s)) \Vert^2_{q^{-1}(\phi(s))} ds
$$

with $\Vert v \Vert^2_{q^{-1}(x)} := v^\top q(x)^{-1} v$, and $S_{tT}(\phi) := +\infty$ if $\phi$ is not absolutely continuous or $\phi(t) \neq x$. Define $G(t, x) := \inf_{\phi}[S_{tT}(\phi) + h(\phi(T))]$, with the infimum over absolutely continuous $\phi : [t, T] \to \mathbb{R}^d$ with $\phi(t) = x$. Let $Q^\varepsilon(t, x; \bar{u})$ be the second-moment function of the importance sampling estimator. Assume $\bar{r}(s, x) = r(x) + q(x)\nabla_x \bar{U}(s, x)$ for all $(s, x)$, and $\int_t^T\int_{\mathbb{T}^d} \Vert \bar{u}(s, \phi(s), y) \Vert^2 \mu(dy|\phi(s)) ds = \int_t^T \langle \nabla_x \bar{U}(s, \phi(s)), q(\phi(s))\nabla_x \bar{U}(s, \phi(s)) \rangle ds$ for every absolutely continuous $\phi$ with $\phi(t) = x$. Assume the limiting variational lower bound

$$
\liminf_{\varepsilon \downarrow 0} -\varepsilon \log Q^\varepsilon(t, x; \bar{u}) \ge \inf_{\phi}\left[\frac{1}{2}\int_t^T \Vert \dot{\phi}(s) - \bar{r}(s, \phi(s)) \Vert^2_{q^{-1}(\phi(s))} ds - \int_t^T\int_{\mathbb{T}^d} \Vert \bar{u}(s, \phi(s), y) \Vert^2 \mu(dy|\phi(s)) ds + 2h(\phi(T))\right]
$$

with the infimum over the same $\phi$. Then

$$
\liminf_{\varepsilon \downarrow 0} -\varepsilon \log Q^\varepsilon(t, x; \bar{u}) \ge G(t, x) + \bar{U}(t, x).
$$

## Depends on

- [Measure-change identity for the multiscale second moment](measure-change-identity-for-multiscale-second-moment.md)

## Proof depends on

- [Measure-change identity for the multiscale second moment](measure-change-identity-for-multiscale-second-moment.md)

## Expansion

- Define, for each $x$, $\mu(dy|x)$ as the unique invariant probability measure on the torus $\mathbb T^d=[0,\lambda]^d$ of the operator $\mathcal L_xf(y)=\langle b(x,y),\nabla f(y)\rangle+\frac12\operatorname{tr}\bigl[\sigma(x,y)\sigma(x,y)^T\nabla\nabla f(y)\bigr]$ with periodic boundary conditions (Dupuis, Spiliopoulos and Wang, 2011, arXiv:1107.5448v1, Section 3.1, Condition 3.2).
- Define the cell corrector $\chi=(\chi_1,\ldots,\chi_d)$, where $\chi_\ell(x,\cdot)$ is the twice differentiable $\lambda$-periodic solution of $\mathcal L_x\chi_\ell(x,y)=b_\ell(x,y)$ with $\int_{\mathbb T^d}\chi_\ell(x,y)\,\mu(dy|x)=0$ (Dupuis, Spiliopoulos and Wang, 2011, arXiv:1107.5448v1, Section 3.1).
- Define the effective drift $r(x)=\int_{\mathbb T^d}\bigl(I+\frac{\partial\chi}{\partial y}\bigr)(x,y)\,c(x,y)\,\mu(dy|x)$ and the effective diffusion $q(x)=\int_{\mathbb T^d}\bigl(I+\frac{\partial\chi}{\partial y}\bigr)(x,y)\,\sigma(x,y)\sigma(x,y)^T\bigl(I+\frac{\partial\chi}{\partial y}\bigr)(x,y)^T\mu(dy|x)$ (Dupuis, Spiliopoulos and Wang, 2011, arXiv:1107.5448v1, Section 3.1).
- Define, for a subsolution $\bar U$, the control $\bar u(s,x,y)=-\sigma(x,y)^T\bigl(I+\frac{\partial\chi}{\partial y}(x,y)\bigr)^T\nabla_x\bar U(s,x)$ (Dupuis, Spiliopoulos and Wang, 2011, arXiv:1107.5448v1, Section 3.2).
- Define the controlled multiscale diffusion $\bar X^\varepsilon$ by $\bar X^\varepsilon(t)=x$ and $d\bar X^\varepsilon(s)=\bigl[\frac{\varepsilon}{\delta}b+c\bigr]\bigl(\bar X^\varepsilon(s),\bar X^\varepsilon(s)/\delta\bigr)ds+\sigma\bigl(\bar X^\varepsilon(s),\bar X^\varepsilon(s)/\delta\bigr)\bigl[\sqrt\varepsilon\,dW(s)-\bar u\bigl(s,\bar X^\varepsilon(s),\bar X^\varepsilon(s)/\delta\bigr)ds\bigr]$ (Dupuis, Spiliopoulos and Wang, 2011, arXiv:1107.5448v1, Section 4, Lemma 4.3).
- Define $Q^\varepsilon(t,x;\bar u)=\bar{\mathrm E}^\varepsilon\bigl[\exp\bigl\{-\frac{2}{\varepsilon}h(X^\varepsilon(T))\bigr\}\bigl(\frac{d\mathrm P}{d\bar{\mathrm P}^\varepsilon}(X^\varepsilon)\bigr)^2\bigr]$ (Dupuis, Spiliopoulos and Wang, 2011, arXiv:1107.5448v1, Section 2.1).

## Sources

- P. Dupuis, K. Spiliopoulos, and H. Wang, *Importance sampling for multiscale diffusions*, Multiscale Model. Simul. 10 (2012), 1–27, Section 4, proof of Theorem 4.1, [SIAM](https://doi.org/10.1137/110842545), [arXiv:1107.5448v1](https://arxiv.org/abs/1107.5448v1).
- Dupuis, Spiliopoulos and Wang, arXiv:1107.5448v1 (2011), read; published as the work cited above.
