# Positive Ollivier–Ricci curvature implies spectral gap and ergodicity

A Markov kernel with strictly positive coarse Ricci curvature $\kappa_0 > 0$ has a unique invariant probability measure $\pi \in \mathcal{P}_1(E)$, contracts $W_1$ exponentially at rate $1 - \kappa_0$, and when reversible has $L^2(\pi)$ spectral gap at least $\kappa_0$.

Let $(E, d)$ be a Polish metric space and let $P$ be a Markov transition kernel on $E$ with $P(x, \cdot) \in \mathcal{P}_1(E)$ for every $x \in E$ and uniformly positive Ollivier–Ricci curvature $\kappa(x, y) \ge \kappa_0 > 0$ for all distinct $x, y \in E$ (so $\kappa_0 \in (0, 1]$).

1. (Wasserstein contraction and unique stationarity) For all $\mu, \nu \in \mathcal{P}_1(E)$ and all integers $n \ge 0$, $W_1(\mu P^n, \nu P^n) \le (1 - \kappa_0)^n W_1(\mu, \nu)$. Consequently, $P$ admits a unique invariant probability measure $\pi \in \mathcal{P}_1(E)$.
2. (Lipschitz contraction) For every $L$-Lipschitz function $f : E \to \mathbb{R}$, $Pf$ is $(1 - \kappa_0) L$-Lipschitz.
3. (Spectral gap for reversible chains) If moreover $P$ is reversible with respect to $\pi$ and $\int d(x, x_0)^2 \, \pi(dx) < \infty$ (so every Lipschitz function belongs to $L^2(\pi)$, where Lipschitz functions are dense), then every eigenvalue $\lambda \ne 1$ of $P$ on $L^2(\pi)$ satisfies $|\lambda| \le 1 - \kappa_0$, and the spectral gap satisfies $\gamma \ge \kappa_0$.

## Proof sketch

For part 1, the Kantorovich–Rubinstein duality formula turns $W_1(P(x,\cdot), P(y,\cdot)) \le (1 - \kappa_0) d(x, y)$ into Lipschitz contraction $\|Pf\|_{\mathrm{Lip}} \le (1 - \kappa_0)\|f\|_{\mathrm{Lip}}$, and duality back yields $W_1(\mu P, \nu P) \le (1 - \kappa_0) W_1(\mu, \nu)$. Completeness of $(\mathcal{P}_1(E), W_1)$ and Banach's fixed-point theorem give the unique invariant measure $\pi$. For part 3, if $f \in L^2(\pi)$ is a nonconstant Lipschitz eigenfunction with $Pf = \lambda f$, then $|\lambda| \|f\|_{\mathrm{Lip}} = \|Pf\|_{\mathrm{Lip}} \le (1 - \kappa_0)\|f\|_{\mathrm{Lip}}$ forces $|\lambda| \le 1 - \kappa_0$; on general $L^2(\pi)$, approximate by Lipschitz functions using $\|P^n f - \pi(f)\|_{L^2} \le \|f\|_{\mathrm{Lip}} \cdot (1 - \kappa_0)^n \operatorname{diam}_2(\pi)$.

## Depends on

- [Ollivier–Ricci coarse curvature of a Markov kernel](ollivier-ricci-coarse-curvature.md)
- [Kantorovich–Rubinstein formula](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md)
- [Spectral gap of a finite Markov kernel, in Dirichlet-form terms](../../../dirichlet-forms/spectral-gap.md)

## Proof depends on

- [Ollivier–Ricci coarse curvature of a Markov kernel](ollivier-ricci-coarse-curvature.md)
- [Wasserstein contraction of Markov kernels](wasserstein-contraction-of-markov-kernels.md)
- [Kantorovich–Rubinstein formula](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md)
- [Optimal couplings exist for the Wasserstein cost](../../../../../MeasureTheory/optimal-transport/monge-kantorovich-existence-theorem/exists-is-coupling-lintegral-eq-transpor.md)
- [Spectral gap of a finite Markov kernel, in Dirichlet-form terms](../../../dirichlet-forms/spectral-gap.md)

## Sources

- Y. Ollivier, *Ricci curvature of Markov chains on metric spaces*, Journal of Functional Analysis 256(3) (2009), 810–864, Propositions 20, 29, and 30, [DOI:10.1016/j.jfa.2008.11.001](https://doi.org/10.1016/j.jfa.2008.11.001).
