# Freidlin–Wentzell large deviation principle for small-noise diffusions

For globally Lipschitz bounded diffusion coefficients, the small-noise Itô diffusion $dX^\varepsilon_t = b(X^\varepsilon_t)\,dt + \sqrt{\varepsilon}\,\sigma(X^\varepsilon_t)\,dW_t$ satisfies a sample-path LDP in $C([0, T], \mathbb{R}^d)$ at speed $\varepsilon^{-1}$ with good rate function $I_{x_0, T}$.

Let $T > 0$, let $d, m \ge 1$, let $b : \mathbb{R}^d \to \mathbb{R}^d$ and $\sigma : \mathbb{R}^d \to \mathbb{R}^{d \times m}$ be bounded and globally Lipschitz, and for $\varepsilon > 0$ let $(X^\varepsilon_t)_{t \in [0, T]}$ be the unique strong solution of

$$
dX^\varepsilon_t = b(X^\varepsilon_t)\, dt + \sqrt{\varepsilon}\, \sigma(X^\varepsilon_t)\, dW_t, \qquad X^\varepsilon_0 = x_0 \in \mathbb{R}^d.
$$

**Theorem (Freidlin–Wentzell).** The action functional $I_{x_0, T}$ is a good rate function on $C([0, T], \mathbb{R}^d)$ endowed with the uniform topology, and as $\varepsilon \downarrow 0$ the family $(X^\varepsilon)_{\varepsilon > 0}$ satisfies the large deviation principle at speed $\varepsilon^{-1}$ with rate function $I_{x_0, T}$: for every Borel set $\Gamma \subset C([0, T], \mathbb{R}^d)$,

$$
-\inf_{\varphi \in \Gamma^\circ} I_{x_0, T}(\varphi) \le \liminf_{\varepsilon \downarrow 0} \varepsilon \log \mathbb{P}(X^\varepsilon \in \Gamma) \le \limsup_{\varepsilon \downarrow 0} \varepsilon \log \mathbb{P}(X^\varepsilon \in \Gamma) \le -\inf_{\varphi \in \bar{\Gamma}} I_{x_0, T}(\varphi).
$$

Moreover, the large deviation bounds hold uniformly over initial points $x_0$ in compact subsets of $\mathbb{R}^d$. When $\sigma$ is state-dependent, the Itô solution map is not continuous in the uniform norm; the proof applies extended contraction via exponentially good piecewise-constant Euler approximations of $X^\varepsilon$.

## Depends on

- [Cameron–Martin space and Freidlin–Wentzell action functional](cameron-martin-space-and-freidlin-wentzell-action-functional.md)
- [Large deviation principle at speed $a_N$](../../large-deviation-principle/satisfies-ldpat-speed.md)
- [Good rate function](../../large-deviation-principle/is-good-rate-function.md)

## Proof depends on

- [Schilder's theorem for small-noise Brownian motion](schilder-theorem-for-small-noise-brownian-motion.md)
- [Contraction principle](../../contraction-principle/satisfies-ldp-map.md)
- [Superexponential tightness, metric form](../../superexponential-tightness-and-product-ldps/exists-is-compact-measure-compl-le-of-me.md)
- [Strong solutions of SDEs with Lipschitz coefficients](../../../stochastic-calculus/sde-lipschitz-exists-unique.md)

## Sources

- A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer (2010; 2nd ed., orig. 1998), Chapter 5, Section 5.6, Theorem 5.6.7, [Springer](https://doi.org/10.1007/978-3-642-03311-7).
- M. I. Freidlin and A. D. Wentzell, *Random Perturbations of Dynamical Systems*, 3rd ed., Springer (2012), Chapter 5, Theorem 5.3.1, [Springer](https://doi.org/10.1007/978-3-642-25847-3).
- M. Boué and P. Dupuis, *A variational representation for certain functionals of Brownian motion*, Ann. Probab. 26 (1998), 1641–1659, Section 4.2, Theorem 4.3, [Project Euclid](https://doi.org/10.1214/aop/1022855876).
