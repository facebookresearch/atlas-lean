# Imbrie's ground-state long-range order in three dimensions

At zero temperature in three dimensions, the ferromagnetic random-field Ising model with sufficiently weak i.i.d. Gaussian random fields exhibits long-range order: the plus-boundary ground state has positive magnetization at the origin with high probability.

Consider the zero-temperature ($\beta = \infty$) nearest-neighbor ferromagnetic RFIM on $\mathbb{Z}^3$ with coupling $J = 1$ and i.i.d. standard Gaussian random fields $(h_x)_{x \in \mathbb{Z}^3}$, scaled by disorder strength $\epsilon > 0$. For each finite box $\Lambda \subset \mathbb{Z}^3$, let $\sigma_{\Lambda, \epsilon h}^{+} \in \{-1, +1\}^\Lambda$ denote the (almost surely unique, since the Gaussian fields have a continuous joint density) ground-state minimizer of

$$
H_{\Lambda, 1, \epsilon h}^{+}(\sigma) = -\sum_{\{x, y\} \subset \Lambda,\, \|x - y\|_1 = 1} \sigma_x \sigma_y - \sum_{x \in \Lambda,\, y \in \partial \Lambda,\, \|x - y\|_1 = 1} \sigma_x - \epsilon \sum_{x \in \Lambda} h_x \sigma_x.
$$

**Theorem (Imbrie, 1984, 1985).** There exists a threshold $\epsilon_0 > 0$ such that for every $0 < \epsilon < \epsilon_0$ and every finite box $\Lambda \subset \mathbb{Z}^3$ containing the origin $0$:

1. (Uniform positive ground-state magnetization.) The probability that the origin spin flips to $-1$ in the plus-boundary ground state is uniformly small in $\Lambda$ and vanishes exponentially as $\epsilon \downarrow 0$: there exist constants $c_1, c_2 > 0$ independent of $\Lambda$ and $\epsilon$ such that

$$
\mathbb{P}\bigl(\sigma_{\Lambda, \epsilon h}^{+}(0) = -1\bigr) \le c_1 \exp\biggl(-\frac{c_2}{\epsilon^2}\biggr) < \frac{1}{2}.
$$

2. (Coexistence of infinite-volume ground states.) Taking $\Lambda \uparrow \mathbb{Z}^3$, the infinite-volume plus and minus ground states $\sigma_{\epsilon h}^{+}$ and $\sigma_{\epsilon h}^{-}$ exist almost surely and are distinct with strictly positive mean magnetization $\mathbb{E}[\sigma_{\epsilon h}^{+}(0)] > 0 > \mathbb{E}[\sigma_{\epsilon h}^{-}(0)]$.

Thus the lower critical dimension of the RFIM at zero temperature is strictly less than $3$ (and together with Aizenman–Wehr, equals $d_l = 2$), refuting the naive dimensional-reduction prediction $d_l = 3$.

## Depends on

- [Random-field Ising model Hamiltonian and Gibbs specification](random-field-ising-hamiltonian-and-gibbs-measure.md): RFIM Hamiltonian and zero-temperature ground states
- [FKG monotonicity and extremal plus/minus states of the RFIM](rfim-fkg-monotonicity-and-plus-minus-states.md): monotonicity of finite-volume plus and minus ground states
- [Imry–Ma domain energy-balance argument](../elastic-interfaces-and-imry-ma/imry-ma-domain-energy-argument.md): three-dimensional surface-area dominance $L^2 \gg L^{3/2}$ motivating multi-scale contours

## Proof depends on

- [FKG monotonicity and extremal plus/minus states of the RFIM](rfim-fkg-monotonicity-and-plus-minus-states.md): monotone limit of plus-boundary ground states as $\Lambda \uparrow \mathbb{Z}^3$
- [Peierls bound](../../gibbs-states-and-phase-transitions/peierls-argument-for-the-ising-model/the-peierls-bound-on-the-square-lattice/peierls-prob-origin-minus-le-uniform.md): Peierls contour representation of spin-flip domains
- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md): Gaussian tail estimates for random-field sums inside contours

## Expansion

Break into: (1) multi-scale decomposition of contours in $\mathbb{Z}^3$ into nested length scales $L_k = L_0^k$ with isoperimetric inequality $|V|^{2/3} \le c |\partial V|$; (2) inductive elimination of small contours inside larger ones to control the renormalized surface tension and random-field fluctuations; (3) probabilistic union bound (entropy versus surface energy minus field gain) over connected contour sets at each scale using Gaussian tail bounds; (4) deduction of the uniform bound $\mathbb{P}(\sigma_{\Lambda, \epsilon h}^+(0) = -1) \le c_1 e^{-c_2 / \epsilon^2}$.

## Sources

- J. Z. Imbrie, "Lower Critical Dimension of the Random-Field Ising Model", *Physical Review Letters* 53 (1984), 1747–1750, [doi:10.1103/PhysRevLett.53.1747](https://doi.org/10.1103/PhysRevLett.53.1747).
- J. Z. Imbrie, "The ground state of the three-dimensional random-field Ising model", *Communications in Mathematical Physics* 98 (1985), 145–176, Theorem 1.1, [doi:10.1007/BF01220505](https://doi.org/10.1007/BF01220505).
