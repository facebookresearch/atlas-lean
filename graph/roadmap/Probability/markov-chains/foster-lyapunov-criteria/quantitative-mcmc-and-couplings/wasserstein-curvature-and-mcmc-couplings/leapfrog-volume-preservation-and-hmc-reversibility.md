# Symplecticity, volume preservation, and reversibility of Metropolis-adjusted HMC

The leapfrog map composed with momentum negation is a volume-preserving involution on phase space, ensuring that the Metropolis-adjusted Hamiltonian Monte Carlo kernel satisfies exact detailed balance with respect to $\pi$ for every step size $h > 0$ and step count $L \ge 1$.

Let $U \in C^2(\mathbb{R}^d, \mathbb{R})$ with $\int_{\mathbb{R}^d} e^{-U(q)} \, dq < \infty$, let $M$ be symmetric positive definite, and let $\Phi_h$ be the leapfrog map for any $h > 0$ and $L \ge 1$.

1. (Symplecticity and volume preservation) $\Phi_h$ preserves the canonical symplectic two-form $dq \wedge dp$, and therefore its Jacobian determinant satisfies $\det(D\Phi_h^L(q, p)) = 1$ for all $(q, p) \in \mathbb{R}^{2d}$.
2. (Time-reversibility / involution) Letting $F(q, p) = (q, -p)$, the map $\Psi := F \circ \Phi_h^L$ is an involution: $\Psi \circ \Psi = \mathrm{id}_{\mathbb{R}^{2d}}$, with $|\det(D\Psi)| = 1$.
3. (Exact $\pi$-reversibility) The Metropolis-adjusted HMC transition kernel $P_{h, L}$ on $\mathbb{R}^d$ is reversible with respect to $\pi(dq) \propto e^{-U(q)} dq$: for all bounded measurable $f, g : \mathbb{R}^d \to \mathbb{R}$,

$$
\int_{\mathbb{R}^d} f(q) \, (P_{h, L} g)(q) \, \pi(dq) = \int_{\mathbb{R}^d} g(q) \, (P_{h, L} f)(q) \, \pi(dq),
$$

and in particular $\pi P_{h, L} = \pi$.

## Proof sketch

Each of the three shear substeps of $\Phi_h$ is upper- or lower-triangular with unit diagonal Jacobian, so $\det(D\Phi_h) = 1$, and symmetry of the half-kick/drift/half-kick splitting gives $F \circ \Phi_h \circ F = \Phi_h^{-1}$, whence $(F \circ \Phi_h^L)^2 = \mathrm{id}$. In the acceptance integral $\iint f(q) g(q^*) \min(e^{-H(q, p)}, e^{-H(q^*, p^*)}) \, dq \, dp$, changing variables via the volume-preserving involution $(q, p) = \Psi(q^*, -p^*)$ and using $H(q^*, -p^*) = H(q^*, p^*)$ exchanges $f$ and $g$, while the rejection term is symmetric on the diagonal.

## Depends on

- [Hamiltonian Monte Carlo and the leapfrog transition kernel](hamiltonian-monte-carlo-and-leapfrog-kernel.md)
- [A probability law at every input](../../../../kernels/markov-kernels/a-probability-law-at-every-input.md)
- [Staggered form of consecutive Verlet steps](../../../../../Analysis/numerical-analysis/discretization-of-differential-equations/geometric-numerical-integration/staggered-leapfrog-eq-stormer-verlet.md)

## Proof depends on

- [Hamiltonian Monte Carlo and the leapfrog transition kernel](hamiltonian-monte-carlo-and-leapfrog-kernel.md)
- [Reversibility of a Markov kernel implies invariance](../../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/metropolis-hastings-with-densities/reversible-kernel-invariance.md)
- [Staggered form of consecutive Verlet steps](../../../../../Analysis/numerical-analysis/discretization-of-differential-equations/geometric-numerical-integration/staggered-leapfrog-eq-stormer-verlet.md)

## Background

- [Detailed balance for Metropolis–Hastings](../../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/mh-detailed-balance.md)
- [Reversibility of the Metropolis–Hastings transition with densities](../../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/metropolis-hastings-with-densities/mh-density-reversibility.md)

## Sources

- R. M. Neal, *MCMC using Hamiltonian dynamics*, in Handbook of Markov Chain Monte Carlo, Chapman & Hall/CRC (2011), Chapter 5, §5.2.3 and §5.3.2, [DOI:10.1201/b10905](https://doi.org/10.1201/b10905).
- N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the Hamiltonian Monte Carlo method*, Acta Numerica 27 (2018), 113–206, §2.2–§2.3, [Cambridge Core](https://www.cambridge.org/core/journals/acta-numerica/volume/FE9D8870B008CF3CD0C8C66CBF573153).
