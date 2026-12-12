# Coupled Hamiltonian Monte Carlo contraction and meeting times

Under $C^2$ gradient-Lipschitz regularity, local strong convexity, and a geometric drift condition, synchronously coupled HMC achieves geometric relaxed-meeting tails at small step sizes, and mixing with a maximally coupled random-walk MH kernel yields exact geometric meeting times.

Let $\pi(q) \propto e^{-U(q)}$ be a target probability density on $\mathbb{R}^d$ satisfying Heng–Jacob Assumptions 4 and 5: $U \in C^2(\mathbb{R}^d, \mathbb{R})$ with globally $\beta$-Lipschitz gradient $\nabla U$, and there exists a nonempty open set $S \subseteq \mathbb{R}^d$ on which $U$ is strongly convex. Assume further that there exists $\tilde{\varepsilon} > 0$ such that for any $\varepsilon \in (0, \tilde{\varepsilon})$ and $L \in \mathbb{N}$, the Metropolis-adjusted HMC kernel $K_{\varepsilon, L}$ satisfies the geometric drift condition $K_{\varepsilon, L} V(q) \le \lambda V(q) + b$ for a measurable $V : \mathbb{R}^d \to [1, \infty)$, $\lambda \in (0, 1)$, $b < \infty$, with $\pi_0(V) < \infty$ and sublevel containment $\{q \in \mathbb{R}^d : V(q) \le \ell_1\} \subseteq \{q \in S : U(q) \le \ell_0\}$ for some $\ell_0 \in (\inf_{q \in S} U(q), \sup_{q \in S} U(q))$ and $\ell_1 > 1$ satisfying $\lambda + 2b(1 - \lambda)^{-1}(1 + \ell_1)^{-1} < 1$.

1. (Geometric relaxed meeting times, Theorem 1) For synchronously coupled HMC (sharing refreshed momenta and acceptance uniforms), for every $\delta > 0$ there exist $\varepsilon_0 \in (0, \tilde{\varepsilon})$ and $L_0 \in \mathbb{N}$ such that, for all $\varepsilon \in (0, \varepsilon_0)$ and $L \in \mathbb{N}$ with $\varepsilon L < \varepsilon_0 L_0$, the relaxed meeting time $\tau_\delta := \inf\{n \ge 0 : \|Q_n^{(1)} - Q_n^{(2)}\|_2 \le \delta\}$ has geometric tails $\mathbb{P}(\tau_\delta > t) \le C_\delta \rho_\delta^t$ ($\rho_\delta \in (0, 1)$).
2. (Exact meeting times via mixture coupling, Theorem 2) Mixing $K_{\varepsilon, L}$ with weight $1 - \gamma$ against a Gaussian random-walk Metropolis–Hastings kernel $K_\sigma$ coupled by a maximal proposal coupling (weight $\gamma \in (0, 1)$), under the additional drift bound $Q_\sigma V(x) \le \mu(V(x) + 1)$ with $\lambda_0 := (1 - \gamma)\lambda + \gamma(1 + \mu) < 1$ and $\lambda_0 + 2((1 - \gamma)b + \gamma\mu)/((1 - \lambda_0)(1 + \ell_1)) < 1$, yields for sufficiently small $\varepsilon, \sigma$ (with $\varepsilon L < \varepsilon_0 L_0$) a faithful coupling with exact meeting time $\tau$ having geometric tails $\mathbb{P}(\tau > n) \le C_0 \kappa^n$ ($\kappa \in (0, 1)$); consequently, for every observable $h$ with $\mathbb{E}[h(X_m)] \to \pi(h)$ and $\sup_{t \ge 0} \mathbb{E}[|h(X_t)|^{2+\eta}] < \infty$ ($\eta > 0$), $H_k(X, Y)$ and $H_{k:m}(X, Y)$ are unbiased for $\pi(h)$ with finite variance.

## Depends on

- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](../glynn-rhee-and-coupled-telescoping/exact-telescoping-and-zero-burn-in-bias.md)
- [Coupled Metropolis–Hastings kernels with maximally coupled proposals](../glynn-rhee-and-coupled-telescoping/maximal-coupling-of-metropolis-hastings-kernels.md)
- [Drift and minorization imply geometric meeting times](drift-and-minorization-implies-geometric-meeting-times.md)

## Proof depends on

- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](../glynn-rhee-and-coupled-telescoping/exact-telescoping-and-zero-burn-in-bias.md)
- [Coupled Metropolis–Hastings kernels with maximally coupled proposals](../glynn-rhee-and-coupled-telescoping/maximal-coupling-of-metropolis-hastings-kernels.md)
- [Drift and minorization imply geometric meeting times](drift-and-minorization-implies-geometric-meeting-times.md)
- [Metropolis–Hastings with densities is reversible](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/general-state-metropolis-hastings-reversibility.md)

## Expansion

Decompose into: (a) local contraction of synchronously coupled leapfrog HMC trajectories on the strongly convex region $S$ (Heng–Jacob Lemma 1); (b) geometric return tails to the sublevel set $\{V \le \ell_1\} \subseteq S$ establishing geometric tails of $\tau_\delta$ (Theorem 1); (c) strictly positive lower bound on one-step coalescence of the maximally coupled Gaussian random-walk MH component when $\|x - y\|_2 \le \delta$ establishing exact geometric meeting times (Theorem 2); and (d) combination with the exact telescoping unbiasedness theorem.

## Sources

- J. Heng and P. E. Jacob, *Unbiased Hamiltonian Monte Carlo with couplings*, Biometrika 106(2) (2019), 287–302, Theorems 1 and 2 (§3.2 and §4.2), [DOI:10.1093/biomet/asy074](https://doi.org/10.1093/biomet/asy074).
