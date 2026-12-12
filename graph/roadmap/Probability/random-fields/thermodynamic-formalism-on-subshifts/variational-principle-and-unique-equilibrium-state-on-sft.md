# Variational principle and uniqueness of equilibrium states on mixing subshifts

For a Hölder potential $\varphi$ on a topologically mixing subshift of finite type, the topological pressure equals $\ln \lambda$, the supremum of $h_\mu(\sigma) + \int \varphi\,d\mu$ over all shift-invariant probability measures, and is uniquely attained by the Bowen–Gibbs measure $\mu_\varphi$.

Let $(\Sigma_A^+, \sigma)$ be a topologically mixing one-sided SFT, let $\mathcal{M}_\sigma(\Sigma_A^+)$ denote the compact convex set of $\sigma$-invariant Borel probability measures on $\Sigma_A^+$, let $h_\mu(\sigma)$ be the Kolmogorov–Sinai entropy of $(\sigma, \mu)$, and let $\varphi \in \mathcal{F}_\theta(\Sigma_A^+, \mathbb{R})$ with Ruelle–Perron–Frobenius leading eigenvalue $\lambda > 0$ and Gibbs measure $\mu_\varphi = h\nu$.

**Identification of topological pressure.** The topological pressure $P(\sigma, \varphi)$ equals

$$
P(\sigma, \varphi) = \ln \lambda = \lim_{n \to \infty} \frac{1}{n} \ln \sum_{[a_0 \dots a_{n-1}]} \exp\!\left(\sup_{x \in [a_0 \dots a_{n-1}]} S_n \varphi(x)\right),
$$

specializing at $\varphi \equiv 0$ to the topological entropy $h_{\mathrm{top}}(\sigma) = \ln \rho(A)$.

**Variational principle and unique equilibrium state.** For every $\mu \in \mathcal{M}_\sigma(\Sigma_A^+)$,

$$
h_\mu(\sigma) + \int_{\Sigma_A^+} \varphi\,d\mu \le P(\sigma, \varphi),
$$

with equality if and only if $\mu = \mu_\varphi$. Thus $\mu_\varphi$ is the unique **equilibrium state** for $\varphi$ on $(\Sigma_A^+, \sigma)$, and the same conclusion holds on the two-sided mixing SFT $(\Sigma_A, \sigma)$ via the natural extension.

## Depends on

- [Bowen's Gibbs property for Ruelle equilibrium measures](bowen-gibbs-measure-property-on-subshifts.md)
- [Kolmogorov–Sinai entropy](../../../Dynamics/ergodic-theory/kolmogorov-sinai-entropy/ks-entropy.md)
- [Topological entropy of a self-map of a compact space](../../../Dynamics/topological-symbolic-dynamics/topological-entropy/topological-entropy.md)

## Proof depends on

- [Bowen's Gibbs property for Ruelle equilibrium measures](bowen-gibbs-measure-property-on-subshifts.md)
- [Ruelle–Perron–Frobenius theorem on mixing subshifts of finite type](ruelle-perron-frobenius-theorem.md)
- [Kolmogorov–Sinai entropy](../../../Dynamics/ergodic-theory/kolmogorov-sinai-entropy/ks-entropy.md)
- [Gibbs' inequality](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy-le-cross-entropy.md)

## Sources

- R. Bowen, *Equilibrium States and the Ergodic Theory of Anosov Diffeomorphisms*, 2nd rev. ed., Lecture Notes in Mathematics 470, Springer (2008), Theorem 1.22, [Springer](https://doi.org/10.1007/978-3-540-77695-6).
- P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79, Springer (1982), Chapter 9, Theorem 9.10, [Springer](https://doi.org/10.1007/978-1-4612-5775-2).
- D. Ruelle, *Thermodynamic Formalism*, 2nd ed., Cambridge University Press (2004), Chapter 5, [Cambridge University Press](https://doi.org/10.1017/CBO9780511617546).
