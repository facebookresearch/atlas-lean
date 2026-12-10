# Infinite-volume canonical free-energy function and Gibbs law

For a sequence of Hamiltonians $H_n$ on $(\Omega_n, \nu_n)$ at scale $V_n \to \infty$, the canonical partition function $Z_n(\beta)$ defines the finite-volume Gibbs law and the limiting scaled free energy $\varphi(\beta)$.

Let $(\Omega_n, \mathcal{F}_n, \nu_n)$, scales $V_n > 0$ ($V_n \to \infty$), and measurable Hamiltonians $H_n : \Omega_n \to \mathbb{R}$ be as in the microcanonical setup, with $k_B = 1$. For inverse temperature $\beta \in \mathbb{R}$, the finite-volume canonical partition function is

$$
Z_n(\beta) = \int_{\Omega_n} e^{-\beta H_n(\omega)}\, d\nu_n(\omega) \in [0, +\infty].
$$

Whenever $0 < Z_n(\beta) < \infty$, the finite-volume canonical Gibbs probability measure on $(\Omega_n, \mathcal{F}_n)$ is

$$
d\mu_{n,\beta}(\omega) = \frac{e^{-\beta H_n(\omega)}}{Z_n(\beta)}\, d\nu_n(\omega).
$$

Whenever the limit exists in $[-\infty, +\infty]$, the infinite-volume scaled free energy $\varphi(\beta)$ is

$$
\varphi(\beta) = -\lim_{n \to \infty} \frac{1}{V_n} \log Z_n(\beta).
$$

When $\nu_n$ is a probability measure, $-\varphi$ is the scaled cumulant generating function of $-H_n$ at scale $V_n$; for a non-normalised reference measure such as counting measure it differs by the offset $\lim_n V_n^{-1} \log \nu_n(\Omega_n)$ when that limit exists. For $\beta > 0$, the Helmholtz free-energy density is $f(\beta) = \beta^{-1} \varphi(\beta)$, while the thermodynamic pressure (for spin systems with $\nu_n$ the counting or normalized product measure) is $\psi(\beta) = -\varphi(\beta)$. By Hölder's inequality, each finite-volume function $\beta \mapsto V_n^{-1} \log Z_n(\beta)$ is convex on the interval where $0 < Z_n(\beta) < \infty$, so $\varphi(\beta)$ is concave wherever it exists and is finite.

## Depends on

- [Partition function of a finite system](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function.md): finite-state canonical partition function generalized here to $(\Omega_n, \nu_n)$
- [Helmholtz free energy from the partition function](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/helmholtz-free-energy.md): finite-volume Helmholtz free energy $-\beta^{-1}\log Z$
- [Microcanonical energy-shell measure and Boltzmann entropy density](microcanonical-phase-space-and-boltzmann-entropy.md): sequence of spaces $(\Omega_n, \nu_n)$, scales $V_n$, and Hamiltonians $H_n$

## Proof depends on

- [Partition function of a finite system](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function.md): finite-volume partition function normalization
- [Microcanonical energy-shell measure and Boltzmann entropy density](microcanonical-phase-space-and-boltzmann-entropy.md): sequence setup for $H_n$ and $V_n$

## Background

- [Pressure from independent copies](../../spin-models/pressure-of-the-ising-model/pressure.md): infinite-volume pressure for independent copies via Fekete subadditivity

## Sources

- R. S. Ellis, K. Haven, and B. Turkington, "Large deviation principles and complete equivalence and nonequivalence results for pure and mixed ensembles", *Journal of Statistical Physics* 101 (2000), 999–1064, §2, [doi:10.1023/A:1026446225804](https://doi.org/10.1023/A:1026446225804).
- H. Touchette, "Equivalence and nonequivalence of ensembles: Thermodynamic, macrostate, and measure levels", *Journal of Statistical Physics* 159 (2015), 987–1016, §2.2, [doi:10.1007/s10955-015-1212-2](https://doi.org/10.1007/s10955-015-1212-2).
