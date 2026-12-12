# Random-field Ising model Hamiltonian and Gibbs specification

The Random-Field Ising Model (RFIM) couples ferromagnetic nearest-neighbor Ising spins on $\mathbb{Z}^d$ to i.i.d. quenched site-dependent external fields $\epsilon h_x$, defining a quenched finite-volume Gibbs specification and infinite-volume DLR states.

Let $d \ge 1$, let $\beta > 0$ be the inverse temperature, let $J > 0$ be the ferromagnetic coupling, and let $\epsilon \ge 0$ be the disorder strength. Let $h = (h_x)_{x \in \mathbb{Z}^d}$ be an i.i.d. family of real-valued random variables defined on $(\Omega, \mathcal{F}, \mathbb{P})$ with common law $\nu$ (typically standard Gaussian $\mathcal{N}(0, 1)$, symmetric bounded, or continuous with finite variance).

**Definition.** For every finite nonempty subset $\Lambda \subset \mathbb{Z}^d$, spin configuration $\sigma \in \{-1, +1\}^{\mathbb{Z}^d}$, boundary configuration $\eta \in \{-1, +1\}^{\mathbb{Z}^d}$, and realization $h \in \mathbb{R}^{\mathbb{Z}^d}$:

1. The *finite-volume RFIM Hamiltonian* in $\Lambda$ with boundary condition $\eta$ is

$$
H_{\Lambda, J, \epsilon h}^{\eta}(\sigma) := -J \sum_{\{x, y\} \subset \Lambda,\, \|x - y\|_1 = 1} \sigma_x \sigma_y - J \sum_{x \in \Lambda,\, y \in \partial \Lambda,\, \|x - y\|_1 = 1} \sigma_x \eta_y - \epsilon \sum_{x \in \Lambda} h_x \sigma_x.
$$

2. The *quenched finite-volume Gibbs measure* $\mu_{\Lambda, \beta, \epsilon h}^{\eta}$ on $\{-1, +1\}^{\mathbb{Z}^d}$ (supported on configurations agreeing with $\eta$ outside $\Lambda$) assigns weight

$$
\mu_{\Lambda, \beta, \epsilon h}^{\eta}(\sigma_\Lambda) = \frac{1}{Z_{\Lambda, \beta, \epsilon h}^{\eta}} \exp\bigl(-\beta\, H_{\Lambda, J, \epsilon h}^{\eta}(\sigma)\bigr),
\qquad
Z_{\Lambda, \beta, \epsilon h}^{\eta} = \sum_{\sigma_\Lambda \in \{-1, +1\}^\Lambda} \exp\bigl(-\beta\, H_{\Lambda, J, \epsilon h}^{\eta}(\sigma)\bigr).
$$

3. For a fixed realization $h$, an infinite-volume probability measure $\mu$ on $\{-1, +1\}^{\mathbb{Z}^d}$ is a *DLR Gibbs state* for the RFIM at parameters $(\beta, J, \epsilon h)$ if its regular conditional distribution inside every finite $\Lambda \subset \mathbb{Z}^d$ given the configuration $\eta$ outside $\Lambda$ equals $\mu_{\Lambda, \beta, \epsilon h}^{\eta}$. The zero-temperature ($\beta = \infty$) *ground states* are configurations $\sigma$ whose energy cannot be strictly lowered by flipping any finite subset $\Lambda \subset \mathbb{Z}^d$.

## Depends on

- [Box energy with a boundary condition](../../gibbs-states-and-phase-transitions/dlr-states-of-the-ising-model/fv-energy.md): finite-volume Ising box energy with boundary condition
- [DLR state of the Ising model on $\mathbb{Z}^d$](../../gibbs-states-and-phase-transitions/dlr-states-of-the-ising-model/is-dlrstate.md): DLR state definition on $\mathbb{Z}^d$
- [Gibbs specifications and the general DLR equation](../../ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/gibbs-specification-and-dlr-equation.md): general Gibbs specification and DLR consistency equation

## Proof depends on

None.

## Sources

- A. Bovier, *Statistical Mechanics of Disordered Systems: A Mathematical Perspective*, Cambridge University Press, 2006, Chapter 7, §7.2, [doi:10.1017/CBO9780511616808](https://doi.org/10.1017/CBO9780511616808).
- M. Aizenman and J. Wehr, "Rounding effects of quenched randomness on first-order phase transitions", *Communications in Mathematical Physics* 130 (1990), 489–528, §2, [doi:10.1007/BF02096933](https://doi.org/10.1007/BF02096933).
