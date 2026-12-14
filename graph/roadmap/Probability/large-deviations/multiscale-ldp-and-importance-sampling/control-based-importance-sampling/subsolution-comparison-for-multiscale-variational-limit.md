# Subsolution comparison for the multiscale variational limit

Fix $T > 0$, $d \ge 1$, $t \in [0, T]$ and $x \in \mathbb{R}^d$. Let $r : \mathbb{R}^d \to \mathbb{R}^d$ and $q : \mathbb{R}^d \to \mathbb{R}^{d \times d}$ be the [effective drift and diffusion](../multiscale-and-interacting-particle-ldp/dupuis-spiliopoulos-multiscale-ldp.md), with $q(x)$ symmetric positive definite for each $x$. Let $h : \mathbb{R}^d \to \mathbb{R}$ be bounded and continuous, and let $\bar{U} \in C^{1,2}([0, T] \times \mathbb{R}^d)$ with uniformly bounded first and second spatial derivatives satisfy the subsolution inequality $\partial_t \bar{U}(s, x) + r(x) \cdot \nabla_x \bar{U}(s, x) - \frac{1}{2}\langle \nabla_x \bar{U}(s, x), q(x)\nabla_x \bar{U}(s, x) \rangle \ge 0$ for all $(s, x) \in [0, T] \times \mathbb{R}^d$, and $\bar{U}(T, x) \le h(x)$ for all $x \in \mathbb{R}^d$. Let $\sigma$ and $\bar{u}$ be as in the [second-moment function](measure-change-identity-for-multiscale-second-moment.md), and let $\chi$ and $\mu$ be as in the [large deviation principle](../multiscale-and-interacting-particle-ldp/dupuis-spiliopoulos-multiscale-ldp.md). Define $\bar{r}$ with $I$ the $d \times d$ identity by

$$
\bar{r}(s, x) := r(x) - \int_{\mathbb{T}^d}\left(I + \frac{\partial\chi}{\partial y}(x, y)\right)\sigma(x, y)\bar{u}(s, x, y)\mu(dy|x).
$$

For absolutely continuous $\phi : [t, T] \to \mathbb{R}^d$ with $\phi(t) = x$, define

$$
S_{tT}(\phi) := \frac{1}{2}\int_t^T \Vert \dot{\phi}(s) - r(\phi(s)) \Vert^2_{q^{-1}(\phi(s))} ds
$$

with $\Vert v \Vert^2_{q^{-1}(x)} := v^\top q(x)^{-1} v$, and $S_{tT}(\phi) := +\infty$ if $\phi$ is not absolutely continuous or $\phi(t) \neq x$. Define $G(t, x) := \inf_{\phi}[S_{tT}(\phi) + h(\phi(T))]$, with the infimum over absolutely continuous $\phi : [t, T] \to \mathbb{R}^d$ with $\phi(t) = x$. Let $Q^\varepsilon(t, x; \bar{u})$ be the [second-moment function](measure-change-identity-for-multiscale-second-moment.md). Assume $\bar{r}(s, x) = r(x) + q(x)\nabla_x \bar{U}(s, x)$ for all $(s, x)$, and $\int_t^T\int_{\mathbb{T}^d} \Vert \bar{u}(s, \phi(s), y) \Vert^2 \mu(dy|\phi(s)) ds = \int_t^T \langle \nabla_x \bar{U}(s, \phi(s)), q(\phi(s))\nabla_x \bar{U}(s, \phi(s)) \rangle ds$ for every absolutely continuous $\phi$ with $\phi(t) = x$. Assume the limiting variational lower bound

$$
\liminf_{\varepsilon \downarrow 0} -\varepsilon \log Q^\varepsilon(t, x; \bar{u}) \ge \inf_{\phi}\left[\frac{1}{2}\int_t^T \Vert \dot{\phi}(s) - \bar{r}(s, \phi(s)) \Vert^2_{q^{-1}(\phi(s))} ds - \int_t^T\int_{\mathbb{T}^d} \Vert \bar{u}(s, \phi(s), y) \Vert^2 \mu(dy|\phi(s)) ds + 2h(\phi(T))\right]
$$

with the infimum over the same $\phi$. Then

$$
\liminf_{\varepsilon \downarrow 0} -\varepsilon \log Q^\varepsilon(t, x; \bar{u}) \ge G(t, x) + \bar{U}(t, x).
$$

## Depends on

- [Measure-change identity for the multiscale second moment](measure-change-identity-for-multiscale-second-moment.md)
- [Performance guarantee and asymptotic optimality of subsolution importance sampling](asymptotic-optimality-of-subsolution-importance-sampling.md)
- [Dupuis–Spiliopoulos large deviation principle for multiscale diffusions](../multiscale-and-interacting-particle-ldp/dupuis-spiliopoulos-multiscale-ldp.md)

## Proof depends on

- [Measure-change identity for the multiscale second moment](measure-change-identity-for-multiscale-second-moment.md)

## Sources

- P. Dupuis, K. Spiliopoulos, and H. Wang, *Importance sampling for multiscale diffusions*, Multiscale Model. Simul. 10 (2012), 1–27, Section 4, proof of Theorem 4.1, [SIAM](https://doi.org/10.1137/110842545), [arXiv:1107.5448v1](https://arxiv.org/abs/1107.5448v1).
- In the source's rewritten minimand after the display labelled VarLim and in the identity for the integral of $\Vert\bar u\Vert^2$, $q(x)$ stands for $q(\phi(s))$.
