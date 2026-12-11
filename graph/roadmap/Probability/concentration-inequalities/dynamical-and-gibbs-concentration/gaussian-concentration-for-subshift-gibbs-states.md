# Gaussian concentration for Gibbs–equilibrium states on mixing subshifts

Every Bowen–Gibbs equilibrium state $\mu_\varphi$ of a Hölder potential on a topologically mixing subshift of finite type admits an exponentially decaying coupling matrix, yielding dimension-free Gaussian concentration for all separately bounded-difference observables of length-$n$ trajectories.

Let $(\Sigma_A^+, \sigma)$ be a topologically mixing one-sided SFT over a finite alphabet $\mathcal{A}$, let $\varphi \in \mathcal{F}_\theta(\Sigma_A^+, \mathbb{R})$ ($\theta \in (0, 1)$), and let $\mu_\varphi = h\nu$ be its unique Gibbs–equilibrium state.

**Exponentially decaying coupling matrix.** Because the Ruelle transfer operator $\mathcal{L}_\varphi$ has a spectral gap on $\mathcal{F}_\theta(\Sigma_A^+)$, there exist constants $C > 0$ and $\gamma \in (0, 1)$ (independent of $n$) such that for every $n \ge 1$ the $n$-block marginal of $\mu_\varphi$ on $\mathcal{A}^n$ admits an upper-triangular coupling matrix satisfying $D_{ij} \le C \gamma^{j - i}$ for all $1 \le i < j \le n$ (and $D_{ii} = 1$), whence $\|D\|_2 \le 1 + \frac{C \gamma}{1 - \gamma} =: K_\varphi < \infty$ uniformly in $n$.

**Uniform Gaussian concentration.** Consequently, for every $n \ge 1$, every function $f : \mathcal{A}^n \to \mathbb{R}$ with $\|\underline{\delta}(f)\|_2 > 0$, and every $t \ge 0$,

$$
\mu_\varphi\!\left(f(x_0, \dots, x_{n-1}) - \mathbb{E}_{\mu_\varphi}[f] \ge t\right) \le \exp\!\left(-\frac{2 t^2}{K_\varphi^2 \sum_{i=1}^n \delta_i(f)^2}\right),
$$

yielding $O(e^{-c n t^2})$ non-asymptotic tail bounds for empirical Birkhoff averages $f(x_0, \dots, x_{n-1}) = \frac{1}{n} \sum_{k=0}^{n-1} g(x_k)$.

## Depends on

- [Chazottes–Collet–Külske–Redig Gaussian concentration inequality](chazottes-collet-kulske-redig-gaussian-concentration.md)
- [Ruelle–Perron–Frobenius theorem on mixing subshifts of finite type](../../random-fields/thermodynamic-formalism-on-subshifts/ruelle-perron-frobenius-theorem.md)
- [Bowen's Gibbs property for Ruelle equilibrium measures](../../random-fields/thermodynamic-formalism-on-subshifts/bowen-gibbs-measure-property-on-subshifts.md)

## Proof depends on

- [Chazottes–Collet–Külske–Redig Gaussian concentration inequality](chazottes-collet-kulske-redig-gaussian-concentration.md)
- [Ruelle–Perron–Frobenius theorem on mixing subshifts of finite type](../../random-fields/thermodynamic-formalism-on-subshifts/ruelle-perron-frobenius-theorem.md)
- [Exponential decay of correlations and central limit theorem for Gibbs states](../../random-fields/thermodynamic-formalism-on-subshifts/exponential-decay-of-correlations-for-gibbs-states.md)

## Sources

- J.-R. Chazottes, P. Collet, C. Külske, and F. Redig, *Concentration inequalities for random fields via coupling*, Probab. Theory Relat. Fields 137(1–2) (2007), 201–225, Section 4, [Springer](https://doi.org/10.1007/s00440-006-0026-1).
- P. Collet, S. Martínez, and B. Schmitt, *Exponential inequalities for dynamical measures of expanding maps of the interval*, Nonlinearity 15(3) (2002), 689–707, [IOP](https://doi.org/10.1088/0951-7715/15/3/311).
