# Cameron–Martin space and Freidlin–Wentzell action functional

The Freidlin–Wentzell action functional assigns to each continuous trajectory $\varphi \in C([0, T], \mathbb{R}^d)$ the minimal quadratic control energy required to steer the noiseless dynamics along $\varphi$.

Let $T > 0$, let $d, m \ge 1$, and let $H^1_0([0, T], \mathbb{R}^m)$ be the **Cameron–Martin space** of absolutely continuous paths $h : [0, T] \to \mathbb{R}^m$ with $h(0) = 0$ and square-integrable weak derivative $\dot{h} \in L^2([0, T], \mathbb{R}^m)$, endowed with the Hilbert norm $\|h\|_{H^1} := \bigl(\int_0^T |\dot{h}(t)|^2\,dt\bigr)^{1/2}$. Let $b : \mathbb{R}^d \to \mathbb{R}^d$ and $\sigma : \mathbb{R}^d \to \mathbb{R}^{d \times m}$ be globally Lipschitz, and fix an initial condition $x_0 \in \mathbb{R}^d$. For each control $u \in L^2([0, T], \mathbb{R}^m)$, let $\mathcal{S}_{x_0}(u) \in C([0, T], \mathbb{R}^d)$ denote the unique solution of the controlled skeleton ODE

$$
\dot{\varphi}(t) = b(\varphi(t)) + \sigma(\varphi(t)) u(t), \qquad \varphi(0) = x_0.
$$

The **Freidlin–Wentzell action functional** $I_{x_0, T} : C([0, T], \mathbb{R}^d) \to [0, \infty]$ is defined by

$$
I_{x_0, T}(\varphi) := \inf \left\{ \frac{1}{2} \int_0^T |u(t)|^2\, dt : u \in L^2([0, T], \mathbb{R}^m),\; \mathcal{S}_{x_0}(u) = \varphi \right\},
$$

with $\inf \emptyset = +\infty$. When $a(x) := \sigma(x)\sigma(x)^\top$ is uniformly positive definite ($a(x) \ge \lambda I_d$, $\lambda > 0$), $I_{x_0, T}(\varphi) < \infty$ if and only if $\varphi$ is absolutely continuous with $\varphi(0) = x_0$ and $\dot{\varphi} - b(\varphi) \in L^2([0, T])$, in which case

$$
I_{x_0, T}(\varphi) = \frac{1}{2} \int_0^T \bigl(\dot{\varphi}(t) - b(\varphi(t))\bigr)^\top a(\varphi(t))^{-1} \bigl(\dot{\varphi}(t) - b(\varphi(t))\bigr)\, dt.
$$

## Depends on

- [Rate function](../../large-deviation-principle/is-rate-function.md)
- [Strong solutions of SDEs with Lipschitz coefficients](../../../stochastic-calculus/sde-lipschitz-exists-unique.md)

## Proof depends on

- [Rate function](../../large-deviation-principle/is-rate-function.md)
- [Strong solutions of SDEs with Lipschitz coefficients](../../../stochastic-calculus/sde-lipschitz-exists-unique.md)

## Sources

- M. I. Freidlin and A. D. Wentzell, *Random Perturbations of Dynamical Systems*, 3rd ed., Grundlehren der mathematischen Wissenschaften 260, Springer (2012), Chapter 3, Section 3.2 and Chapter 5, Section 5.3, [Springer](https://doi.org/10.1007/978-3-642-25847-3).
- A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Stochastic Modelling and Applied Probability 38, Springer (2010; 2nd ed., orig. 1998), Chapter 5, Section 5.6, [Springer](https://doi.org/10.1007/978-3-642-03311-7).
- M. Boué and P. Dupuis, *A variational representation for certain functionals of Brownian motion*, Ann. Probab. 26 (1998), 1641–1659, Section 4.2, Theorem 4.3, [Project Euclid](https://doi.org/10.1214/aop/1022855876).
- P. Dupuis and K. Spiliopoulos, *Large deviations for multiscale diffusion via weak convergence methods*, Stochastic Process. Appl. 122 (2012), 1947–1987, Section 2 (Equation (2.7)), Lemma 5.1, and Theorem 5.2 (for $b = 0$), [Elsevier](https://doi.org/10.1016/j.spa.2011.12.006), [arXiv:1011.5933v1](https://arxiv.org/abs/1011.5933v1).
