# Variational Monte Carlo local-energy estimator

Variational Monte Carlo expresses the Rayleigh quotient of a trial wavefunction $\psi_\theta$ as the expectation of the local energy $E_L(x) = (H\psi_\theta)(x)/\psi_\theta(x)$ under the Born probability law $p_\theta(x) \propto |\psi_\theta(x)|^2$, avoiding the sign problem.

Let $H = H^\dagger$ be a Hermitian Hamiltonian on a finite-dimensional Hilbert space $\mathcal{H} \cong \mathbb{C}^\Omega$ with orthonormal basis $\{|x\rangle : x \in \Omega\}$, and let $\psi_\theta \in \mathcal{H}$ be a nonzero trial wavefunction ($\|\psi_\theta\|_2 > 0$). Define the **Born probability distribution** on $\Omega$ and the **local energy** on the support $\Omega_+ := \{x \in \Omega : \psi_\theta(x) \ne 0\}$ by

$$
p_\theta(x) := \frac{|\psi_\theta(x)|^2}{\sum_{y \in \Omega} |\psi_\theta(y)|^2}, \qquad E_L(x) := \frac{\langle x | H | \psi_\theta \rangle}{\langle x | \psi_\theta \rangle} = \sum_{y \in \Omega} H_{xy} \frac{\psi_\theta(y)}{\psi_\theta(x)} \qquad (x \in \Omega_+).
$$

Because $p_\theta(x) \ge 0$ and $\sum_{x \in \Omega} p_\theta(x) = 1$ for every nonzero complex or real $\psi_\theta$, sampling $X^{(1)}, \dots, X^{(M)}$ from $p_\theta$ (e.g., via Metropolis–Hastings requiring only amplitude ratios $|\psi_\theta(x')/\psi_\theta(x)|^2$) yields the **Variational Monte Carlo (VMC) energy estimator** $\widehat{E}_{\mathrm{VMC}} := \frac{1}{M} \sum_{m=1}^M \operatorname{Re} E_L(X^{(m)})$.

## Depends on

- [Finite-dimensional quantum partition function and thermal expectations](quantum-partition-function-and-thermal-expectations.md)
- [Importance-sampling estimate](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/is-estimate.md)
- [The Monte Carlo estimator is unbiased](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/integral-mc-estimate.md)

## Proof depends on

- [Finite-dimensional quantum partition function and thermal expectations](quantum-partition-function-and-thermal-expectations.md)
- [Importance-sampling estimate](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/is-estimate.md)
- [The Monte Carlo estimator is unbiased](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/integral-mc-estimate.md)

## Sources

- W. M. C. Foulkes, L. Mitas, R. J. Needs, and G. Rajagopal, *Quantum Monte Carlo simulations of solids*, Reviews of Modern Physics 73(1) (2001), 33–83, §II.A–§II.B, [DOI:10.1103/RevModPhys.73.33](https://doi.org/10.1103/RevModPhys.73.33).
- F. Becca and S. Sorella, *Quantum Monte Carlo Approaches for Correlated Systems*, Cambridge University Press (2017), Chapter 2, §2.1, [DOI:10.1017/9781316417041](https://doi.org/10.1017/9781316417041).
