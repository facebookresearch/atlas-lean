# Exponential variance and sample-complexity blow-up from the sign problem

In sign-reweighted QMC with $\pm 1$ signs, the relative standard error of the average-sign denominator scales as $\langle S \rangle^{-1} M^{-1/2} = e^{\beta N \Delta f} M^{-1/2}$, requiring $M = \Omega(\varepsilon^{-2} e^{2\beta N \Delta f})$ samples whenever $\beta N \Delta f$ is bounded away from zero.

In a sign-reweighted QMC ensemble with positive weights $|w(c)|$, signs $s(c) \in \{-1, +1\}$ (supported on $w(c) \ne 0$), and average sign $\langle S \rangle = Z / Z_{\mathrm{bos}} = \exp(-\beta N \Delta f) \in (0, 1]$, let $C_1, \dots, C_M$ be $M \ge 1$ i.i.d. draws from $p_{\mathrm{bos}}$ and set $\widehat{S}_M := \frac{1}{M} \sum_{i=1}^M s(C_i)$.

1. (Exact relative error of the sign denominator) Since $s(C_i)^2 = 1$, $\operatorname{Var}_{p_{\mathrm{bos}}}(s) = 1 - \langle S \rangle^2$, and the relative standard error of $\widehat{S}_M$ is

$$
\frac{\sqrt{\operatorname{Var}(\widehat{S}_M)}}{\langle S \rangle} = \frac{\sqrt{1 - \langle S \rangle^2}}{\sqrt{M} \, \langle S \rangle} = \frac{\sqrt{e^{2\beta N \Delta f} - 1}}{\sqrt{M}}.
$$

2. (Exponential sample complexity) To achieve relative standard error at most $\varepsilon > 0$ on $\widehat{S}_M$, the required sample size is

$$
M \ge \frac{e^{2 \beta N \Delta f} - 1}{\varepsilon^2},
$$

which scales as $\Omega\bigl(\varepsilon^{-2} e^{2 \beta N \Delta f}\bigr)$ whenever $\beta N \Delta f$ is bounded away from $0$, growing exponentially in both system size $N$ and inverse temperature $\beta$ whenever $\Delta f$ is bounded below by a positive constant (and Troyer and Wiese note that the relative error of the numerator $\langle A s \rangle_{\mathrm{bos}}$ similarly grows exponentially).

## Depends on

- [QMC average sign and bosonic free-energy difference](qmc-average-sign-and-free-energy-difference.md)
- [Variance of Importance Sampling and the Optimal Proposal](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/variance-of-importance-sampling-and-the-optimal-proposal.md)

## Proof depends on

- [QMC average sign and bosonic free-energy difference](qmc-average-sign-and-free-energy-difference.md)
- [Variance of Importance Sampling and the Optimal Proposal](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/variance-of-importance-sampling-and-the-optimal-proposal.md)

## Sources

- M. Troyer and U.-J. Wiese, *Computational complexity and fundamental limitations to fermionic quantum Monte Carlo simulations*, Physical Review Letters 94(17) (2005), 170201, Eqs. (6)–(8), [DOI:10.1103/PhysRevLett.94.170201](https://doi.org/10.1103/PhysRevLett.94.170201), [arXiv:cond-mat/0408370](https://arxiv.org/abs/cond-mat/0408370).
