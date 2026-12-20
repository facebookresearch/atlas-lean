# Hamiltonian Monte Carlo and the leapfrog transition kernel

Hamiltonian Monte Carlo lifts a target density $\pi(q) \propto e^{-U(q)}$ on $\mathbb{R}^d$ to phase space with Gaussian momentum, integrates Hamilton's equations via $L$ leapfrog steps of size $h > 0$, and optionally applies a Metropolis accept-reject correction.

Let $U \in C^1(\mathbb{R}^d, \mathbb{R})$ be a potential with finite normalizing constant $Z = \int_{\mathbb{R}^d} e^{-U(q)} \, dq \in (0, \infty)$, target density $\pi(q) = Z^{-1} e^{-U(q)}$, and symmetric positive-definite mass matrix $M \in \mathbb{R}^{d \times d}$. The separable Hamiltonian on phase space $(q, p) \in \mathbb{R}^d \times \mathbb{R}^d$ is $H(q, p) = U(q) + \frac{1}{2} p^\top M^{-1} p$, with canonical Gibbs measure $\mu(dq, dp) \propto e^{-H(q, p)} \, dq \, dp$.

For step size $h > 0$, one **Störmer–Verlet (leapfrog) step** $\Phi_h : (q, p) \mapsto (q', p')$ is

$$
p_{1/2} = p - \frac{h}{2} \nabla U(q), \qquad q' = q + h M^{-1} p_{1/2}, \qquad p' = p_{1/2} - \frac{h}{2} \nabla U(q').
$$

For $L \ge 1$ leapfrog steps, let $(q^*, p^*) = \Phi_h^L(q, p)$ and let $F(q, p) = (q, -p)$ be the momentum-flip involution. One transition of **Metropolis-adjusted HMC** from $q$ draws $p \sim \mathcal{N}(0, M)$, proposes $(q^*, -p^*) = (F \circ \Phi_h^L)(q, p)$, and accepts $q^*$ with probability $\alpha(q, p) = \min\bigl(1, \exp(H(q, p) - H(q^*, p^*))\bigr)$, remaining at $q$ upon rejection. **Unadjusted HMC** accepts $q^*$ unconditionally; **ideal HMC** (assuming globally Lipschitz $\nabla U$ so the Hamiltonian flow exists globally for all times) replaces $\Phi_h^L$ by the exact Hamiltonian flow $\varphi_T$ for duration $T > 0$.

## Depends on

- [Markov chain construction theorem](../../../construction-of-markov-chains/markov-chain-construction.md)
- [Metropolis–Hastings with densities is reversible](../../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/general-state-metropolis-hastings-reversibility.md)
- [Staggered form of consecutive Verlet steps](../../../../../Analysis/numerical-analysis/discretization-of-differential-equations/geometric-numerical-integration/staggered-leapfrog-eq-stormer-verlet.md)

## Proof depends on

- [Markov chain construction theorem](../../../construction-of-markov-chains/markov-chain-construction.md)
- [Metropolis–Hastings with densities is reversible](../../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/general-state-metropolis-hastings-reversibility.md)
- [Staggered form of consecutive Verlet steps](../../../../../Analysis/numerical-analysis/discretization-of-differential-equations/geometric-numerical-integration/staggered-leapfrog-eq-stormer-verlet.md)

## Sources

- R. M. Neal, *MCMC using Hamiltonian dynamics*, in Handbook of Markov Chain Monte Carlo, Chapman & Hall/CRC (2011), Chapter 5, §5.2–§5.3, [DOI:10.1201/b10905](https://doi.org/10.1201/b10905).
- N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the Hamiltonian Monte Carlo method*, Acta Numerica 27 (2018), 113–206, §2.1–§2.3, [Cambridge Core](https://www.cambridge.org/core/journals/acta-numerica/volume/FE9D8870B008CF3CD0C8C66CBF573153).
