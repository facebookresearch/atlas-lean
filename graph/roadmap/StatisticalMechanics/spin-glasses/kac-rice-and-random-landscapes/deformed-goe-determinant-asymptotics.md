# Exponential asymptotics of the deformed GOE determinant

The expected absolute determinant of a rank-one deformed, shifted $\mathrm{GOE}$ matrix grows at speed $N$ with rate the semicircle logarithmic potential $\Phi_\star$ evaluated at the shift, uniformly over compact sets of the deformation amplitude and the shift, and with a matching lower bound after averaging over an arbitrarily small window.

Let $J_N := \theta\, e_1 e_1^\top + W_{N-1} - t\, I_{N-1}$, where $W_{N-1} \sim \mathrm{GOE}(N-1)$ is normalized with off-diagonal variance $1/(N-1)$ and diagonal variance $2/(N-1)$, so that its limiting spectral measure is the semicircle law on $[-2, 2]$. Let

$$
\Phi_\star(t) := \begin{cases}
\dfrac{t^2}{4} - \dfrac{1}{2}, & |t| \le 2, \\[8pt]
\dfrac{t^2}{4} - \dfrac{1}{2} - \dfrac{|t|}{4}\sqrt{t^2 - 4} + \log\Bigl(\sqrt{\dfrac{t^2}{4} - 1} + \dfrac{|t|}{2}\Bigr), & |t| > 2,
\end{cases}
$$

which is the logarithmic potential $\Phi_\star(t) = \int \log|y - t|\, \sigma_{sc}(dy)$ of the semicircle law on $[-2, 2]$.


**Proposition (uniform upper bound).** For every $U_0, T_0 > 0$ and all compact $U' \subset [-U_0, U_0]$, $T' \subset [-T_0, T_0]$, writing $E' := U' \times T'$,

$$
\limsup_{N \to \infty} \ \sup_{(\theta, t) \in E'} \ \frac{1}{N} \log \mathbb{E}\bigl[|\det J_N|\bigr] \ \le\ \sup_{t \in T'} \Phi_\star(t).
$$

**Proposition (window lower bound).** For every $\delta > 0$ and every $(\theta_0, t_0)$, with $E_0^\delta := (\theta_0 - \delta, \theta_0 + \delta) \times (t_0 - \delta, t_0 + \delta)$,

$$
\liminf_{N \to \infty} \frac{1}{N} \log \int_{(\theta, t) \in E_0^\delta} \mathbb{E}\bigl[|\det J_N|\bigr]\, d\theta\, dt \ \ge\ \Phi_\star(t_0).
$$

## Depends on

- [Spiked tensor conditional Hessian as a rank-one GOE perturbation](spiked-hessian-rank-one-goe-perturbation.md): the matrix $J_N$ and its parameters
- [Semicircle distribution](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/semicircle-law.md): the semicircle law $\sigma_{sc}$ on $[-2, 2]$
- [Semicircle logarithmic potential and GOE extreme-eigenvalue rate function](goe-determinant-representation-and-semicircle-potential.md): the potential $\Omega$ of the semicircle on $[-\sqrt{2}, \sqrt{2}]$, with $\Phi_\star(t) = \Omega(t/\sqrt{2}) + \tfrac{1}{2}\log 2$

## Proof depends on

- [Ben Arous–Guionnet large deviation principle](../../../Probability/large-deviations/ben-arous-guionnet-large-deviations/ben-arous-guionnet-ldp.md): the large deviation principle for the empirical spectral measure
- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md): the joint eigenvalue density of the deformed ensemble through the Harish-Chandra–Itzykson–Zuber spherical integral
- [Semicircle logarithmic potential and GOE extreme-eigenvalue rate function](goe-determinant-representation-and-semicircle-potential.md): the closed form of $\Omega$, from which $\Phi_\star(t) = \Omega(t/\sqrt{2}) + \tfrac{1}{2}\log 2$

## Sources

- G. Ben Arous, S. Mei, A. Montanari, and M. Nica, "The Landscape of the Spiked Tensor Model", *Communications on Pure and Applied Mathematics* 72 (2019), 2282–2330, Proposition 4.10(b) and (c) (§4.5, p. 2302), with $\Phi_\star$ as in (2.3) (p. 2287) and its identification with the semicircle logarithmic potential (p. 2309), [doi:10.1002/cpa.21861](https://doi.org/10.1002/cpa.21861).
- A. Guionnet and M. Maïda, "A Fourier view on the $R$-transform and related asymptotics of spherical integrals", *Journal of Functional Analysis* 222 (2005), 435–490, Theorem 6, [doi:10.1016/j.jfa.2004.09.015](https://doi.org/10.1016/j.jfa.2004.09.015), used through Lemma 4.9 (p. 2299) of the above.
