# VMC variational upper bound and zero-variance principle

The expectation of the VMC local energy equals the Rayleigh quotient of $\psi_\theta$ and upper-bounds the exact ground-state energy $E_0$, while, when $\langle x | H | \psi_\theta \rangle = 0$ for every $x$ with $\psi_\theta(x) = 0$, its variance equals the squared residual norm and vanishes if and only if $\psi_\theta$ is an exact eigenstate of $H$.

Let $H = H^\dagger$ be a Hermitian Hamiltonian on a finite-dimensional Hilbert space $\mathcal{H} \cong \mathbb{C}^\Omega$ with ground-state energy $E_0$, and let $\psi_\theta \in \mathcal{H}$ be a nonzero trial wavefunction with Born probability law $p_\theta(x) = |\psi_\theta(x)|^2 / \|\psi_\theta\|_2^2$ and local energy $E_L(x) = (H\psi_\theta)(x)/\psi_\theta(x)$ on $\Omega_+ = \{x : \psi_\theta(x) \ne 0\}$.

1. (Exact Rayleigh quotient and variational upper bound)

$$
\mathbb{E}_{p_\theta}[E_L(X)] = \frac{\langle \psi_\theta | H | \psi_\theta \rangle}{\langle \psi_\theta | \psi_\theta \rangle} \ge E_0.
$$

2. (Zero-variance principle) Assume $\langle x | H | \psi_\theta \rangle = 0$ for every $x \notin \Omega_+$ (in particular whenever $\psi_\theta(x) \ne 0$ for all $x \in \Omega$). Then the variance of the local energy satisfies

$$
\operatorname{Var}_{p_\theta}\bigl(E_L(X)\bigr) := \mathbb{E}_{p_\theta}\!\left[\bigl|E_L(X) - \mathbb{E}_{p_\theta}[E_L]\bigr|^2\right] = \frac{\|(H - E_\theta I) \psi_\theta\|_2^2}{\|\psi_\theta\|_2^2},
$$

where $E_\theta := \mathbb{E}_{p_\theta}[E_L]$. Consequently, $\operatorname{Var}_{p_\theta}(E_L) = 0$ if and only if $H \psi_\theta = E_\theta \psi_\theta$, i.e., $\psi_\theta$ is an exact eigenstate of $H$.

## Depends on

- [Variational Monte Carlo local-energy estimator](variational-monte-carlo-local-energy-estimator.md)
- [Ground state energy of a local Hamiltonian](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/ground-energy.md)
- [Rayleigh quotient lower bound by minimum eigenvalue](../../../../Chemistry/quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/rayleigh-quotient-ge-eigenvalues-min.md)
- [Variance of Importance Sampling and the Optimal Proposal](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/variance-of-importance-sampling-and-the-optimal-proposal.md)

## Proof depends on

- [Variational Monte Carlo local-energy estimator](variational-monte-carlo-local-energy-estimator.md)
- [Ground state energy of a local Hamiltonian](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/ground-energy.md)
- [Rayleigh quotient lower bound by minimum eigenvalue](../../../../Chemistry/quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/rayleigh-quotient-ge-eigenvalues-min.md)
- [Variance of Importance Sampling and the Optimal Proposal](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/variance-of-importance-sampling-and-the-optimal-proposal.md)

## Sources

- W. M. C. Foulkes, L. Mitas, R. J. Needs, and G. Rajagopal, *Quantum Monte Carlo simulations of solids*, Reviews of Modern Physics 73(1) (2001), 33–83, §II.B, [DOI:10.1103/RevModPhys.73.33](https://doi.org/10.1103/RevModPhys.73.33).
- F. Becca and S. Sorella, *Quantum Monte Carlo Approaches for Correlated Systems*, Cambridge University Press (2017), Chapter 2, §2.1, [DOI:10.1017/9781316417041](https://doi.org/10.1017/9781316417041).
