# Itô trick and Kipnis–Varadhan $H_{-1}$ bound for stationary processes

For a stationary Markov process whose time-reversal shares the same symmetric Dirichlet form $\mathcal{E}(f, f) = \langle f, (-\mathcal{L}_0) f \rangle_\mu$, combining forward and backward Dynkin martingales cancels the antisymmetric drift and bounds time integrals purely by the symmetric $H_{-1}(\mathcal{L}_0)$ norm.

Let $(X_t)_{t \in [0, T]}$ be a stationary Markov process on a state space $(E, \mu)$ with infinitesimal generator $\mathcal{L} = \mathcal{L}_0 + \mathcal{A}$ on $L^2(\mu)$, where $\mathcal{L}_0 = \frac{1}{2}(\mathcal{L} + \mathcal{L}^*)$ is symmetric nonpositive and $\mathcal{A} = \frac{1}{2}(\mathcal{L} - \mathcal{L}^*)$ is antisymmetric in $L^2(\mu)$, so the time-reversed process $\hat{X}_t := X_{T - t}$ has generator $\mathcal{L}^* = \mathcal{L}_0 - \mathcal{A}$. Define the symmetric Sobolev norm $\|G\|_{-1}^2 := \sup_{f \in \mathcal{D}(\mathcal{L}_0)} \{2\langle G, f \rangle_\mu - \langle f, (-\mathcal{L}_0) f \rangle_\mu\}$.

**Lemma (Kipnis–Varadhan–Itô trick).** For every $G \in L^2(\mu)$ with $\|G\|_{-1} < \infty$ and every $T > 0$:

1. *(Maximal $L^2$ additive-functional bound.)*

$$
\mathbb{E}_\mu\!\left[\sup_{0 \le t \le T} \left|\int_0^t G(X_s)\, ds\right|^2\right] \le 20\, T\, \|G\|_{-1}^2.
$$

2. *(Generator resolvent identity.)* For every $\mu_L > 0$, solving the resolvent equation $(\mu_L - \mathcal{L}) u = G$ yields $\int_0^T G(X_s)\,ds = u(X_0) - u(X_T) + \mu_L \int_0^T u(X_s)\,ds + M_T^u$, where $M^u$ is a martingale with $\mathbb{E}_\mu[(M_T^u)^2] = 2 T \langle u, (-\mathcal{L}_0) u \rangle_\mu$.

The proof solves $(\lambda_0 - \mathcal{L}_0) f = G$ for $\lambda_0 = T^{-1}$, applies Dynkin's formula to $f(X_t)$ forward in time and to $f(\hat{X}_t)$ backward in time, and adds the two identities so that the antisymmetric generator $\mathcal{A} f$ cancels identically, leaving only forward and backward martingales bounded via Doob's $L^2$ maximal inequality.

## Depends on

- [Dirichlet form](../../../markov-chains/dirichlet-forms/is-dirichlet-form.md)
- [Doob's $L^2$ maximal inequality in continuous time](../../../martingales/doob-s-maximal-inequalities/lintegral-i-sup-sq-le-of-continuous.md)

## Proof depends on

- [Dirichlet form](../../../markov-chains/dirichlet-forms/is-dirichlet-form.md)
- [Doob's $L^2$ maximal inequality in continuous time](../../../martingales/doob-s-maximal-inequalities/lintegral-i-sup-sq-le-of-continuous.md)

## Sources

- T. Komorowski, C. Landim, and S. Olla, *Fluctuations in Markov Processes: Time Symmetry and Martingale Approximation*, Grundlehren der mathematischen Wissenschaften 345, Springer (2012), Chapter 2, Lemma 2.4, [Springer](https://doi.org/10.1007/978-3-642-29880-6).
- P. Gonçalves and M. Jara, *Nonlinear fluctuations of weakly asymmetric interacting particle systems*, Arch. Ration. Mech. Anal. 212 (2014), 597–644, Section 3.1, Proposition 5, [Springer](https://doi.org/10.1007/s00205-013-0693-x).
- M. Gubinelli and M. Jara, *Regularization by noise and stochastic Burgers equations*, Stoch. Partial Differ. Equ. Anal. Comput. 1 (2013), 325–350, Section 3, Lemma 1, [Springer](https://doi.org/10.1007/s40072-013-0011-5).
