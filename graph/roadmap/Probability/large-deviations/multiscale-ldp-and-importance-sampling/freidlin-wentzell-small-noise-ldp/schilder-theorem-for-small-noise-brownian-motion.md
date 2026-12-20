# Schilder's theorem for small-noise Brownian motion

The scaled Brownian motion $\sqrt{\varepsilon} W$ satisfies a sample-path large deviation principle in $C_0([0, T], \mathbb{R}^m)$ at speed $\varepsilon^{-1}$ with good rate function given by half the squared Cameron–Martin norm.

Let $T > 0$, let $m \ge 1$, let $(W_t)_{t \in [0, T]}$ be a standard $m$-dimensional Brownian motion, and endow $C_0([0, T], \mathbb{R}^m) := \{\varphi \in C([0, T], \mathbb{R}^m) : \varphi(0) = 0\}$ with the uniform norm $\|\varphi\|_\infty := \sup_{0 \le t \le T} |\varphi(t)|$. Define $I_W : C_0([0, T], \mathbb{R}^m) \to [0, \infty]$ by

$$
I_W(\varphi) := \begin{cases} \frac{1}{2} \int_0^T |\dot{\varphi}(t)|^2\, dt, & \varphi \in H^1_0([0, T], \mathbb{R}^m), \\ +\infty, & \text{otherwise.} \end{cases}
$$

**Theorem (Schilder).** The functional $I_W$ is a good rate function on $C_0([0, T], \mathbb{R}^m)$ (every sublevel set $\{I_W \le \alpha\}$ is compact in the uniform topology), and as $\varepsilon \downarrow 0$ the laws of $\sqrt{\varepsilon} W$ satisfy the large deviation principle on $C_0([0, T], \mathbb{R}^m)$ at speed $\varepsilon^{-1}$: for every Borel set $\Gamma \subset C_0([0, T], \mathbb{R}^m)$,

$$
-\inf_{\varphi \in \Gamma^\circ} I_W(\varphi) \le \liminf_{\varepsilon \downarrow 0} \varepsilon \log \mathbb{P}(\sqrt{\varepsilon} W \in \Gamma) \le \limsup_{\varepsilon \downarrow 0} \varepsilon \log \mathbb{P}(\sqrt{\varepsilon} W \in \Gamma) \le -\inf_{\varphi \in \bar{\Gamma}} I_W(\varphi).
$$

## Depends on

- [Cameron–Martin space and Freidlin–Wentzell action functional](cameron-martin-space-and-freidlin-wentzell-action-functional.md)
- [Large deviation principle at speed $a_N$](../../large-deviation-principle/satisfies-ldpat-speed.md)
- [Good rate function](../../large-deviation-principle/is-good-rate-function.md)
- [Multidimensional Brownian motion](../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

- [Cameron–Martin space and Freidlin–Wentzell action functional](cameron-martin-space-and-freidlin-wentzell-action-functional.md)
- [Large deviation principle at speed $a_N$](../../large-deviation-principle/satisfies-ldpat-speed.md)
- [Good rate function](../../large-deviation-principle/is-good-rate-function.md)
- [Girsanov's theorem for bounded progressive drift](../../../stochastic-calculus/it-s-formula/girsanov-theorem-for-bounded-progressive-drift.md)

## Sources

- A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer (2010; 2nd ed., orig. 1998), Chapter 5, Section 5.2, Theorem 5.2.3, [Springer](https://doi.org/10.1007/978-3-642-03311-7).
- M. I. Freidlin and A. D. Wentzell, *Random Perturbations of Dynamical Systems*, 3rd ed., Springer (2012), Chapter 3, Theorem 3.2.2, [Springer](https://doi.org/10.1007/978-3-642-25847-3).
- M. Boué and P. Dupuis, *A variational representation for certain functionals of Brownian motion*, Ann. Probab. 26 (1998), 1641–1659, Section 4.2, Theorem 4.3, [Project Euclid](https://doi.org/10.1214/aop/1022855876).
- P. Dupuis and K. Spiliopoulos, *Large deviations for multiscale diffusion via weak convergence methods*, Stochastic Process. Appl. 122 (2012), 1947–1987, Theorem 5.3 (for $b = c = 0$, $\sigma = I$), [Elsevier](https://doi.org/10.1016/j.spa.2011.12.006), [arXiv:1011.5933v1](https://arxiv.org/abs/1011.5933v1).
