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

- [Random-field Ising model Hamiltonian and Gibbs specification](random-field-ising-hamiltonian-and-gibbs-measure.md): the finite-volume energy and infinite-volume ground states

## Proof depends on

- [Local RFIM ground states in a fixed rectangle](imbrie-local-ground-state.md): the normalization and boundary convention of (2.5)
- [Almost sure uniqueness of the plus-boundary RFIM minimizer](imbrie-finite-volume-uniqueness.md)
- [Inclusion of minus sites in plus-boundary ground states](imbrie-minus-site-inclusion.md)
- [A local criterion for a minus spin in the RFIM ground state](imbrie-minus-site-criterion.md)
- [Dyadic aggregates of RFIM contour increments](imbrie-dyadic-contour-aggregate.md)
- [Bounding a minus spin by negative contour aggregates](imbrie-spin-to-aggregate-bound.md)
- [Lower tail of a dyadic RFIM contour aggregate](imbrie-aggregate-lower-tail.md)

## Expansion

- The uniform summation bound (6.2) for the dyadic classes of boxes containing a fixed site.
- Equivalence of the minimizers for the energy above and the normalization in (1.1).
- Extension of the centered-rectangle estimate (1.3) to all finite boxes containing the origin.
- Existence of both ground-state limits for the stated exhaustion, beyond the centered-cube plus limit (1.6).
- The two strict mean magnetization inequalities and almost-sure distinctness of the limiting states.
- The zero-temperature result in two dimensions needed for the lower critical dimension.

## Background

- [Imry–Ma domain energy-balance argument](../elastic-interfaces-and-imry-ma/imry-ma-domain-energy-argument.md)
- [Peierls bound](../../gibbs-states-and-phase-transitions/peierls-argument-for-the-ising-model/the-peierls-bound-on-the-square-lattice/peierls-prob-origin-minus-le-uniform.md)
- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md)
- [FKG monotonicity and extremal plus/minus states of the RFIM](rfim-fkg-monotonicity-and-plus-minus-states.md)
- [Aizenman–Wehr uniqueness of Gibbs states in two dimensions](aizenman-wehr-uniqueness-of-rfim-gibbs-states.md)

## Sources

- J. Z. Imbrie, [Lower Critical Dimension of the Random-Field Ising Model](https://uva.theopenscholar.com/files/john-imbrie/files/imbrieprl1984.pdf), *Physical Review Letters* **53** (1984), 1747–1750, published version, p. 1747 (model and centered cubes), p. 1748, (2)–(5) (local energies).
- J. Z. Imbrie, [The Ground State of the Three-Dimensional Random-Field Ising Model](https://uva.theopenscholar.com/files/john-imbrie/files/groundstate.pdf), *Communications in Mathematical Physics* **98** (1985), 145–176, published version, §1, (1.1)–(1.2), Theorem 1.1 and (1.3)–(1.6), pp. 145–147; §2, (2.5), p. 152; §4, Proposition 4.1 and (4.2), p. 161; §6, (6.1)–(6.2), pp. 172–173.
