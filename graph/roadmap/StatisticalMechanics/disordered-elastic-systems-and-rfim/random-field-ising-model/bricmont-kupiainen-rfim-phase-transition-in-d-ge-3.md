# Positive-temperature phase transition of the RFIM in d ≥ 3

In dimensions $d \ge 3$, the nearest-neighbor random-field Ising model with i.i.d. Gaussian random fields exhibits long-range ferromagnetic order at sufficiently low positive temperature and weak disorder, confirming $d_l = 2$ as the exact lower critical dimension.

Let $d \ge 3$, let $J = 1$, and let $(h_x)_{x \in \mathbb{Z}^d}$ be i.i.d. standard Gaussian random variables $\mathcal{N}(0, 1)$ (or centered sub-Gaussian random variables with variance $1$). Consider the positive-temperature RFIM Gibbs states $\mu_{\beta, \epsilon h}^{+}$ and $\mu_{\beta, \epsilon h}^{-}$ at inverse temperature $\beta > 0$ and disorder strength $\epsilon > 0$.

**Theorem (Bricmont–Kupiainen, 1988; Ding–Zhuang, 2024).** For every dimension $d \ge 3$, there exist thresholds $\beta_0(d) < \infty$ and $\epsilon_0(d) > 0$ such that whenever $\beta > \beta_0(d)$ and $0 \le \epsilon < \epsilon_0(d)$:

1. (Positive spontaneous magnetization.) The extremal plus-boundary infinite-volume Gibbs state has strictly positive disorder-averaged magnetization at the origin:

$$
\mathbb{E}\bigl[\mu_{\beta, \epsilon h}^{+}(\sigma_0)\bigr] > 0.
$$

2. (Coexistence of multiple Gibbs states.) For $\mathbb{P}$-almost every realization $h$ of the random fields,

$$
\mu_{\beta, \epsilon h}^{+} \neq \mu_{\beta, \epsilon h}^{-} \qquad \mathbb{P}\text{-a.s.}
$$

Together with the Aizenman–Wehr uniqueness theorem in $d \le 2$, this establishes $d_l = 2$ as the exact lower critical dimension of the positive-temperature random-field Ising model. Moreover, Ding–Zhuang (2024) provide a short Peierls-type contour proof via a disorder-dependent contour energy shift and greedy lattice animal / Gaussian supremum bounds that extends directly to the $q$-state random-field Potts model for all $q \ge 2$ and $d \ge 3$.

## Depends on

- [Random-field Ising model Hamiltonian and Gibbs specification](random-field-ising-hamiltonian-and-gibbs-measure.md): RFIM finite-volume Gibbs specification and DLR states
- [FKG monotonicity and extremal plus/minus states of the RFIM](rfim-fkg-monotonicity-and-plus-minus-states.md): extremal states $\mu_{\beta, \epsilon h}^{\pm}$ and non-uniqueness criterion
- [Imbrie's ground-state long-range order in three dimensions](imbrie-plus-boundary-order-and-ground-state-coexistence.md): zero-temperature 3D long-range order benchmark
- [Peierls' theorem](../../gibbs-states-and-phase-transitions/phase-transition-of-the-ising-model/pup-exists-positive-magnetization.md): zero-field ferromagnetic Ising Peierls phase transition in $d \ge 2$

## Proof depends on

- [FKG monotonicity and extremal plus/minus states of the RFIM](rfim-fkg-monotonicity-and-plus-minus-states.md): FKG monotonicity and ergodic $0$–$1$ upgrading of $\mathbb{E}[\mu^+(\sigma_0)] > 0$ to a.s. non-uniqueness
- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md): Gaussian concentration for the supremum of random-field sums over contours
- [Flipping the spins and the random fields on a finite set](flipping-spins-and-random-fields-on-a-set.md): comparison of the weights and Gaussian bounds for the change of the free energy
- [Lattice isoperimetric bound for finite sets](../../ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/lattice-isoperimetric-bound-for-finite-sets.md): volume of a finite set against its exterior vertex boundary

## Background

- [Pirogov–Sinai contour partition function as a polymer model](../../ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/pirogov-sinai-contour-polymer-representation.md): translation-invariant low-temperature contour framework; this identity is not a proof input for the quenched RFIM theorem

## Expansion

Break along the Ding–Zhuang (2024) Peierls-style proof (or the Bricmont–Kupiainen 1988 renormalization group proof): (1) discrete isoperimetric inequality in $\mathbb{Z}^d$ ($d \ge 3$) bounding the volume enclosed by a contour of surface area $A$ by $C_d A^{d/(d-1)}$, which has [a page](../../ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/lattice-isoperimetric-bound-for-finite-sets.md) for the exterior vertex boundary; (2) Gaussian supremum bound for the maximum random-field gain over all contours of fixed surface area $A$ containing the origin (exploiting $A^{d/(2(d-1))} = o(A)$ for $d \ge 3$); (3) shifted-field contour flipping map preserving Gaussian Radon–Nikodym control (the Ding–Zhuang field-flip involution), for which [a page](flipping-spins-and-random-fields-on-a-set.md) gives the comparison of weights and the Gaussian bounds for fixed sets, also for the differences that step (2) needs; (4) Peierls sum convergence giving $\mathbb{E}[\mu_{\Lambda, \beta, \epsilon h}^+(\sigma_0 = -1)] < 1/2$ uniformly in $\Lambda$.

## Sources

- J. Bricmont and A. Kupiainen, "Phase transition in the 3d random field Ising model", *Communications in Mathematical Physics* 116 (1988), 539–572, Theorem 1, [doi:10.1007/BF01224901](https://doi.org/10.1007/BF01224901).
- J. Ding and Z. Zhuang, "Long range order for random field Ising and Potts models", *Communications on Pure and Applied Mathematics* 77 (2024), 37–51, Theorem 1.1, [doi:10.1002/cpa.22127](https://doi.org/10.1002/cpa.22127).
- A. Bovier, *Statistical Mechanics of Disordered Systems: A Mathematical Perspective*, Cambridge University Press, 2006, Chapter 7, §7.4, [doi:10.1017/CBO9780511616808](https://doi.org/10.1017/CBO9780511616808).
