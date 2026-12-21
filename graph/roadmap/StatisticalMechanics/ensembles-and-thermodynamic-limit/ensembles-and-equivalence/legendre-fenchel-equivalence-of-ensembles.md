# Legendre–Fenchel equivalence of microcanonical and canonical ensembles

When the mean energy satisfies a large deviation principle with rate function $-s(u)$, the canonical free energy $\varphi(\beta)$ is the Legendre–Fenchel transform of $s$, and $s(u)$ is recovered from $\varphi$ if and only if $s$ equals its concave envelope at $u$.

Let $(\Omega_n, \mathcal{F}_n, \nu_n)$ be probability spaces with scale $V_n \to \infty$ and measurable energy densities $h_n = H_n / V_n : \Omega_n \to \mathbb{R}$. Assume that the laws of $h_n$ under $\nu_n$ satisfy a large deviation principle at speed $V_n$ with a good rate function $I : \mathbb{R} \to [0, +\infty]$, and write $s(u) = -I(u) \in [-\infty, 0]$ for the microcanonical entropy density. Assume further the exponential moment tail condition for every $\beta \in \mathbb{R}$:

$$
\lim_{M \to \infty} \limsup_{n \to \infty} \frac{1}{V_n} \log \int_{\{-\beta h_n \ge M\}} e^{-\beta V_n h_n}\, d\nu_n = -\infty.
$$

**Theorem.**

1. (Varadhan / Laplace–Legendre formula.) For every $\beta \in \mathbb{R}$, the canonical free-energy function

$$
\varphi(\beta) = -\lim_{n \to \infty} \frac{1}{V_n} \log \int_{\Omega_n} e^{-\beta V_n h_n}\, d\nu_n
$$

exists and equals the concave Legendre–Fenchel transform of $s$:

$$
\varphi(\beta) = \inf_{u \in \mathbb{R}} \big(\beta u - s(u)\big) = -\sup_{u \in \mathbb{R}} \big(-\beta u - I(u)\big).
$$

2. (Duality and thermodynamic equivalence.) Define the concave envelope $s^{**}(u) = \inf_{\beta \in \mathbb{R}} (\beta u - \varphi(\beta))$. By the Fenchel–Moreau theorem applied to the proper lower semicontinuous function $I = -s$, $s^{**}$ is the smallest upper semicontinuous concave function satisfying $s^{**} \ge s$. Consequently, the inverse Legendre–Fenchel relation

$$
s(u) = \inf_{\beta \in \mathbb{R}} \big(\beta u - \varphi(\beta)\big)
$$

holds at $u \in \mathbb{R}$ if and only if $s(u) = s^{**}(u)$ (and on the relative interior $\operatorname{ri}(\operatorname{dom} s^{**})$, this holds if and only if $s$ has a finite supporting line at $u$).

3. (Macrostate equivalence and nonequivalence.) If $s$ is concave everywhere (as in short-range additive systems), then $s = s^{**}$ identically and the ensembles are thermodynamically equivalent at every $u$. Whenever $s(u) < s^{**}(u)$ (a nonconcave region, typical of long-range mean-field systems with first-order transitions), no inverse temperature $\beta$ realizes $u$ as a canonical equilibrium energy density (ensemble nonequivalence).

## Depends on

- [Microcanonical energy-shell measure and Boltzmann entropy density](microcanonical-phase-space-and-boltzmann-entropy.md): microcanonical Boltzmann entropy density $s(u) = -I(u)$
- [Infinite-volume canonical free-energy function and Gibbs law](canonical-free-energy-and-gibbs-measure.md): canonical free-energy function $\varphi(\beta)$
- [Fenchel–Moreau theorem](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-moreau.md): Fenchel–Moreau biconjugate identity $I^{**} = I$ for closed convex $I$
- [Varadhan's integral lemma](../../../Probability/large-deviations/varadhan-s-integral-lemma/tendsto-log-lintegral-exp.md): Varadhan's integral lemma evaluating $V_n^{-1}\log \int e^{-\beta V_n h_n} d\nu_n$

## Proof depends on

- [Microcanonical energy-shell measure and Boltzmann entropy density](microcanonical-phase-space-and-boltzmann-entropy.md): identification of $-s$ with the large-deviation rate function
- [Infinite-volume canonical free-energy function and Gibbs law](canonical-free-energy-and-gibbs-measure.md): definition of $\varphi(\beta)$
- [Fenchel–Moreau theorem](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-moreau.md): characterization of $s^{**}$ as the closed concave hull of $s$
- [Varadhan's integral lemma](../../../Probability/large-deviations/varadhan-s-integral-lemma/tendsto-log-lintegral-exp.md): exponential-integral Laplace asymptotic
- [Gibbs variational principle](../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/is-greatest-integral-sub-kl-div.md): finite-volume variational duality between free energy and relative entropy

## Sources

- R. S. Ellis, K. Haven, and B. Turkington, "Large deviation principles and complete equivalence and nonequivalence results for pure and mixed ensembles", *Journal of Statistical Physics* 101 (2000), 999–1064, Theorems 2.4, 3.1, and 3.4, [doi:10.1023/A:1026446225804](https://doi.org/10.1023/A:1026446225804).
- H. Touchette, "Equivalence and nonequivalence of ensembles: Thermodynamic, macrostate, and measure levels", *Journal of Statistical Physics* 159 (2015), 987–1016, Theorem 3.1 and §3.2, [doi:10.1007/s10955-015-1212-2](https://doi.org/10.1007/s10955-015-1212-2).
