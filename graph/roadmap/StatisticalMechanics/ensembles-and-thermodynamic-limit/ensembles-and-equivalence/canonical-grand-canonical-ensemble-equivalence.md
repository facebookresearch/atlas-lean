# Equivalence of canonical and grand-canonical ensembles for stable tempered systems

For a stable, tempered classical continuum gas in $\mathbb{R}^d$, the canonical free-energy density $f(\beta,\rho)$ is convex in density $\rho \ge 0$, and the grand-canonical pressure $p(\beta,\mu)$ is its exact Legendre–Fenchel transform.

Let $d \ge 1$, fix $\beta > 0$, and let $\Phi : \mathbb{R}^d \to (-\infty, +\infty]$ be an even, measurable pair potential that is stable (with stability constant $B \ge 0$) and tempered (regular at infinity). Let $\rho_{\max} \in (0, +\infty]$ be the close-packing density above which every configuration in large boxes has infinite energy (with $\rho_{\max} = +\infty$ if $\Phi$ has no hard core).

**Theorem.**

1. For every density $\rho \in [0, \rho_{\max})$ and every Fisher-regular sequence of domains $(\Lambda_n)$ with $N_n / |\Lambda_n| \to \rho$ (in particular along cubes or balls), the canonical Helmholtz free-energy density

$$
f(\beta, \rho) = -\lim_{n \to \infty} \frac{1}{\beta |\Lambda_n|} \log Q_{\Lambda_n}(\beta, N_n)
$$

exists, is independent of the Fisher-regular sequence, and extends to a proper, closed, convex function $f(\beta, \cdot) : [0, \infty) \to (-\infty, +\infty]$ (taking $+\infty$ for $\rho > \rho_{\max}$).

2. In configurational units where $z = e^{\beta\mu}$, the grand-canonical thermodynamic pressure $p(\beta, \mu)$ (limit of $(\beta |\Lambda_n|)^{-1} \log \Xi_{\Lambda_n}(\beta, e^{\beta\mu})$) and the canonical free-energy density $f(\beta, \rho)$ are Legendre–Fenchel duals for every $\mu \in \mathbb{R}$ and $\rho \ge 0$:

$$
p(\beta, \mu) = \sup_{\rho \ge 0} \big(\mu \rho - f(\beta, \rho)\big),
\qquad
f(\beta, \rho) = \sup_{\mu \in \mathbb{R}} \big(\mu \rho - p(\beta, \mu)\big).
$$

3. A flat segment (affine region) of $f(\beta, \rho)$ on $[\rho_1, \rho_2]$ corresponds via duality to a jump discontinuity of $\partial_\mu p(\beta, \mu)$ at the coexistence chemical potential $\mu^*$ (a first-order liquid–gas phase transition).

## Depends on

- [Infinite-volume canonical free-energy function and Gibbs law](canonical-free-energy-and-gibbs-measure.md): canonical free-energy density definition
- [Continuum grand-canonical partition function and grand potential](grand-canonical-ensemble-and-grand-potential.md): grand-canonical partition function and pressure
- [Ruelle stability, superstability, and temperedness of pair potentials](../ruelle-thermodynamic-limit/ruelle-stability-and-temperedness.md): stability and temperedness hypotheses on the pair potential $\Phi$
- [Van Hove convergence of bounded domains](../ruelle-thermodynamic-limit/van-hove-convergence-of-domains.md): Van Hove domain convergence for the grand-canonical pressure
- [Ruelle's theorem on existence of thermodynamic pressure](../ruelle-thermodynamic-limit/ruelle-existence-of-thermodynamic-pressure.md): existence of the grand-canonical thermodynamic pressure $p(\beta,\mu)$
- [Fenchel–Moreau theorem](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-moreau.md): Fenchel–Moreau duality inverting the convex conjugate

## Proof depends on

- [Ruelle's theorem on existence of thermodynamic pressure](../ruelle-thermodynamic-limit/ruelle-existence-of-thermodynamic-pressure.md): existence and bounds of the grand-canonical pressure $p(\beta, \mu)$
- [Fenchel–Moreau theorem](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-moreau.md): biconjugate identity recovering $f(\beta,\rho)$ from $p(\beta,\mu)$

## Expansion

Expand into: (1) definition of Fisher-regular sequences of domains and proof of existence, convexity, and sequence-independence of the canonical free-energy density $f(\beta, \rho)$ for stable tempered potentials (Fisher 1964; Ruelle §3.4, Theorem 3.4.6); (2) term-by-term Laplace/maximum-term sandwich on $\Xi_\Lambda = \sum_N e^{\beta\mu N} Q_\Lambda(\beta, N)$ proving $p(\beta, \mu) = \sup_{\rho \ge 0}(\mu\rho - f(\beta, \rho))$; (3) Fenchel–Moreau inversion recovering $f(\beta, \rho)$ from $p(\beta, \mu)$ and relating affine segments to derivative jumps.

## Sources

- D. Ruelle, *Statistical Mechanics: Rigorous Results*, W. A. Benjamin, 1969, Chapter 3, Theorem 3.4.6 and Corollary 3.4.7, [doi:10.1142/4090](https://doi.org/10.1142/4090).
- M. E. Fisher, "The free energy of a macroscopic system", *Archive for Rational Mechanics and Analysis* 17 (1964), 377–410, §4, [doi:10.1007/BF00250473](https://doi.org/10.1007/BF00250473).
