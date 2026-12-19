# Stochastic reconfiguration (quantum natural gradient) in VMC

Stochastic reconfiguration preconditions variational Monte Carlo parameter updates by the Fubini–Study quantum geometric tensor $S$, projecting an infinitesimal imaginary-time step $e^{-\delta\tau H} |\psi_\theta\rangle$ onto the tangent space of the variational manifold.

Let $\theta \mapsto |\psi_\theta\rangle \in \mathcal{H} \setminus \{0\}$ ($\theta \in \Theta \subseteq \mathbb{R}^p$ open) be a smoothly parameterized family of trial wavefunctions on a finite-dimensional Hilbert space $\mathcal{H} \cong \mathbb{C}^\Omega$ with $\psi_\theta(x) \ne 0$ for all $x \in \Omega$ and $\theta \in \Theta$, let $H$ be a Hermitian Hamiltonian on $\mathcal{H}$, and let $E(\theta) := \langle \psi_\theta | H | \psi_\theta \rangle / \langle \psi_\theta | \psi_\theta \rangle$. For each $j \in \{1, \dots, p\}$ and $x \in \Omega_+ = \{y : \psi_\theta(y) \ne 0\}$, define the **log-derivative observable** $O_j(x) := \partial_{\theta_j} \log \psi_\theta(x)$. Under the Born distribution $p_\theta(x) = |\psi_\theta(x)|^2 / \|\psi_\theta\|_2^2$, define the **quantum geometric tensor (Fubini–Study metric)** $S(\theta) \in \mathbb{R}^{p \times p}$ and **energy force vector** $f(\theta) \in \mathbb{R}^p$ by

$$
S_{ij}(\theta) := \operatorname{Re}\!\Bigl(\mathbb{E}_{p_\theta}\bigl[O_i^* O_j\bigr] - \mathbb{E}_{p_\theta}[O_i^*]\,\mathbb{E}_{p_\theta}[O_j]\Bigr), \qquad f_i(\theta) := -\operatorname{Re}\!\Bigl(\mathbb{E}_{p_\theta}\bigl[O_i^* E_L\bigr] - \mathbb{E}_{p_\theta}[O_i^*]\,\mathbb{E}_{p_\theta}[E_L]\Bigr).
$$

The **stochastic reconfiguration (SR)** parameter update with learning rate $\eta > 0$ and regularization $\lambda \ge 0$ (required to be $\lambda > 0$ when $S(\theta)$ is singular) solves $(S(\theta) + \lambda I_p) \Delta\theta = \eta f(\theta)$. Because $-\frac{1}{2}\nabla_\theta E(\theta) = f(\theta)$ and $S(\theta)$ is positive semidefinite, every non-degenerate step satisfies $\nabla_\theta E(\theta)^\top \Delta\theta \le 0$.

## Depends on

- [Variational Monte Carlo local-energy estimator](variational-monte-carlo-local-energy-estimator.md)
- [Imaginary-time ground-state projection and spectral-gap convergence](imaginary-time-projector-ground-state-convergence.md)

## Proof depends on

- [Variational Monte Carlo local-energy estimator](variational-monte-carlo-local-energy-estimator.md)
- [VMC variational upper bound and zero-variance principle](vmc-variational-upper-bound-and-zero-variance-principle.md)

## Sources

- S. Sorella, *Green function Monte Carlo with stochastic reconfiguration*, Physical Review Letters 80(20) (1998), 4558–4561, [DOI:10.1103/PhysRevLett.80.4558](https://doi.org/10.1103/PhysRevLett.80.4558).
- S. Sorella, *Generalized Lanczos algorithm for variational quantum Monte Carlo*, Physical Review B 64(2) (2001), 024512, §II, [DOI:10.1103/PhysRevB.64.024512](https://doi.org/10.1103/PhysRevB.64.024512).
- F. Becca and S. Sorella, *Quantum Monte Carlo Approaches for Correlated Systems*, Cambridge University Press (2017), Chapter 6, [DOI:10.1017/9781316417041](https://doi.org/10.1017/9781316417041).
