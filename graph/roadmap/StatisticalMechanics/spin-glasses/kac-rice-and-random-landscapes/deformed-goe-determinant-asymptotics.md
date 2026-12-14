# Exponential asymptotics of the deformed GOE determinant

The expected absolute determinant of a rank-one deformed, shifted $\mathrm{GOE}$ matrix grows at speed $N$ with rate the semicircle logarithmic potential $\Phi_\star$ evaluated at the shift, uniformly over compact sets of the deformation amplitude and the shift, and with a matching lower bound after averaging over an arbitrarily small window.

Let $J_N := \theta\, e_1 e_1^\top + W_{N-1} - t\, I_{N-1}$ with $W_{N-1} \sim \mathrm{GOE}(N-1)$ normalized to limiting semicircle support $[-2, 2]$, and let $\Phi_\star$ be the semicircle logarithmic potential.

**Proposition (uniform upper bound).** For every $U_0, T_0 > 0$ and all compact $U' \subset [-U_0, U_0]$, $T' \subset [-T_0, T_0]$, writing $E' := U' \times T'$,

$$
\limsup_{N \to \infty} \ \sup_{(\theta, t) \in E'} \ \frac{1}{N} \log \mathbb{E}\bigl[|\det J_N|\bigr] \ \le\ \sup_{t \in T'} \Phi_\star(t).
$$

**Proposition (window lower bound).** For every $\delta > 0$ and every $(\theta_0, t_0)$, with $E_0^\delta := (\theta_0 - \delta, \theta_0 + \delta) \times (t_0 - \delta, t_0 + \delta)$,

$$
\liminf_{N \to \infty} \frac{1}{N} \log \int_{(\theta, t) \in E_0^\delta} \mathbb{E}\bigl[|\det J_N|\bigr]\, d\theta\, dt \ \ge\ \Phi_\star(t_0).
$$

The deformation $\theta$ does not appear in either rate: a rank-one perturbation moves at most one eigenvalue, which costs nothing at exponential scale in the determinant alone. It is the negative-definiteness constraint, not the determinant, that makes $\theta$ matter; that is [the local-maximum page](local-maximum-complexity-via-maida-rate.md).

The proof writes the expected determinant against the joint eigenvalue density of the deformed ensemble, in which the deformation enters through the Harish-Chandra–Itzykson–Zuber spherical integral $I_N(\theta, x)$. Its exponential rate $J(\mu, x, \theta) = \lim N^{-1} \log I_N(\theta, x)$ exists for a compactly supported limiting spectral measure $\mu$, and at the semicircle law

$$
J(\sigma_{sc}, x, \theta) = \begin{cases}
\theta^2/4, & 0 < \theta \le 1,\ x \in [2, \rho(\theta)], \\[4pt]
\tfrac{1}{2}\bigl[\theta x - 1 - \log \theta - \Phi_\star(x)\bigr], & \theta \ge 1,\ x \ge 2, \text{ or } 0 < \theta \le 1,\ x > \rho(\theta).
\end{cases}
$$

Together with the large deviation principle for the empirical spectral measure of a $\mathrm{GOE}$ matrix, this gives both bounds, the upper one uniformly in $(\theta, t)$ on compacts.

## Depends on

- [Spiked tensor conditional Hessian as a rank-one GOE perturbation](spiked-hessian-rank-one-goe-perturbation.md): the matrix $J_N$ and its parameters
- [Semicircle logarithmic potential and GOE extreme-eigenvalue rate function](goe-determinant-representation-and-semicircle-potential.md): the semicircle logarithmic potential $\Phi_\star$

## Proof depends on

- [Ben Arous–Guionnet large deviation principle](../../../Probability/large-deviations/ben-arous-guionnet-large-deviations/ben-arous-guionnet-ldp.md): the large deviation principle for the empirical spectral measure
- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md): the joint eigenvalue density of the deformed ensemble through the Harish-Chandra–Itzykson–Zuber spherical integral
- [Semicircle logarithmic potential and GOE extreme-eigenvalue rate function](goe-determinant-representation-and-semicircle-potential.md): the evaluation of the spherical-integral rate at the semicircle law

## Sources

- G. Ben Arous, S. Mei, A. Montanari, and M. Nica, "The Landscape of the Spiked Tensor Model", *Communications on Pure and Applied Mathematics* 72 (2019), 2282–2330, the proof of Theorem 1, parts (b) and (c) of its key proposition, with the spherical-integral evaluation at the semicircle law, [doi:10.1002/cpa.21861](https://doi.org/10.1002/cpa.21861).
- A. Guionnet and M. Maïda, "A Fourier view on the $R$-transform and related asymptotics of spherical integrals", *Journal of Functional Analysis* 222 (2005), 435–490, Theorem 6, [doi:10.1016/j.jfa.2004.09.015](https://doi.org/10.1016/j.jfa.2004.09.015).
