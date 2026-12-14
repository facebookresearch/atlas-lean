# Microcanonical energy-shell measure and Boltzmann entropy density

For a sequence of finite-volume systems with state spaces $\Omega_n$, reference measures $\nu_n$, and mean energy $h_n = H_n / V_n$, the microcanonical Boltzmann entropy density $s(u)$ is the exponential growth rate of the energy-shell measure around energy density $u \in \mathbb{R}$.

Let $(\Omega_n, \mathcal{F}_n, \nu_n)$ be a sequence of measure spaces (probability, finite or $\sigma$-finite) indexed by $n \ge 1$ with diverging scale $V_n > 0$ ($V_n \to \infty$), and let $H_n : \Omega_n \to \mathbb{R}$ be measurable Hamiltonians with mean energy density $h_n(\omega) = H_n(\omega) / V_n$.

For an energy density $u \in \mathbb{R}$ and shell half-width $\delta > 0$, define the finite-volume energy shell

$$
\Sigma_{n,\delta}(u) = \{\omega \in \Omega_n : |h_n(\omega) - u| \le \delta\}.
$$

Whenever $0 < \nu_n(\Sigma_{n,\delta}(u)) < \infty$, the finite-volume microcanonical probability measure on $\Sigma_{n,\delta}(u)$ is the normalized restriction

$$
\mu_{n,u,\delta}(A) = \frac{\nu_n(A \cap \Sigma_{n,\delta}(u))}{\nu_n(\Sigma_{n,\delta}(u))}.
$$

In units with $k_B = 1$, the upper and lower microcanonical Boltzmann entropy densities at $u \in \mathbb{R}$ are

$$
\overline{s}(u) = \lim_{\delta \downarrow 0} \limsup_{n \to \infty} \frac{1}{V_n} \log \nu_n(\Sigma_{n,\delta}(u)),
\qquad
\underline{s}(u) = \lim_{\delta \downarrow 0} \liminf_{n \to \infty} \frac{1}{V_n} \log \nu_n(\Sigma_{n,\delta}(u)),
$$

taking values in $[-\infty, +\infty]$ with $\log 0 = -\infty$. When $\underline{s}(u) = \overline{s}(u)$ for all $u \in \mathbb{R}$, their common value $s(u)$ is the microcanonical Boltzmann entropy density; when $\nu_n$ is a probability measure and the laws of $h_n$ satisfy a large deviation principle at speed $V_n$, its rate function satisfies $I(u) = -s(u) \in [0, +\infty]$.

For a classical $N$-particle continuum system in a bounded domain $\Lambda \subset \mathbb{R}^d$ with phase space $\Lambda^N \times \mathbb{R}^{dN}$, the reference measure used here is the corrected Liouville measure $(N!\, h^{dN})^{-1} dx\,dp$ (where $h > 0$ is a fixed action scale). It is $\sigma$-finite with infinite total mass, so it fits the definitions above only where the energy shells have finite measure, for example when $H$ is the kinetic energy plus a potential bounded below.

## Depends on

- [Large deviation principle at speed](../../../Probability/large-deviations/large-deviation-principle/satisfies-ldpat-speed.md): the large deviation principle at speed $V_n$ for the laws of $h_n$

## Proof depends on

None.

## Sources

- D. Ruelle, *Statistical Mechanics: Rigorous Results*, W. A. Benjamin, 1969 (reprinted World Scientific, 1999), Chapter 3, §§3.1–3.4, [doi:10.1142/4090](https://doi.org/10.1142/4090).
- R. S. Ellis, *Entropy, Large Deviations, and Statistical Mechanics*, Grundlehren der mathematischen Wissenschaften 271, Springer, 1985, Chapter I and §II.4, [doi:10.1007/978-1-4613-8533-2](https://doi.org/10.1007/978-1-4613-8533-2).
- H. Touchette, "Equivalence and nonequivalence of ensembles: Thermodynamic, macrostate, and measure levels", *Journal of Statistical Physics* 159 (2015), 987–1016, §2, [doi:10.1007/s10955-015-1212-2](https://doi.org/10.1007/s10955-015-1212-2).
