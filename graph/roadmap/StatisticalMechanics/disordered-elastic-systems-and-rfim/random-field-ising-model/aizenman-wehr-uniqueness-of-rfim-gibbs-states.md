# Aizenman–Wehr uniqueness of random-field Ising Gibbs states in d ≤ 2

In one and two dimensions, the nearest-neighbor Ising model in an i.i.d. random field of any nonzero strength has, at each positive temperature and uniform field, a unique Gibbs state for almost every realization of the field.

Let $d \in \{1, 2\}$, $\beta > 0$, $J > 0$ and $\epsilon > 0$, and let $h = (h_x)_{x \in \mathbb{Z}^d}$ be i.i.d. real random variables with

$$
\mathbb{E}[h_0] = 0, \qquad \mathbb{E}[h_0^2] = 1, \qquad \mathbb{E}\bigl[e^{s h_0}\bigr] < \infty \quad \text{for all } s \in \mathbb{R}.
$$

For a uniform field $B \in \mathbb{R}$, the *random-field Ising model at $(\beta, J, B + \epsilon h)$* is the [random-field Ising specification](random-field-ising-hamiltonian-and-gibbs-measure.md) with the site fields $\epsilon h_x$ replaced by $B + \epsilon h_x$.

**Theorem (Aizenman–Wehr, 1990, Corollary 4.3).** For every $B \in \mathbb R$, for $\mathbb P$-almost every $h$ the random-field Ising model at $(\beta, J, B + \epsilon h)$ has exactly one DLR Gibbs state. In particular its extremal states coincide, $\mu^+_{\beta, B + \epsilon h} = \mu^-_{\beta, B + \epsilon h}$.

## Depends on

- [Random-field Ising model Hamiltonian and Gibbs specification](random-field-ising-hamiltonian-and-gibbs-measure.md): the specification and its DLR Gibbs states
- [FKG monotonicity and extremal plus/minus states of the RFIM](rfim-fkg-monotonicity-and-plus-minus-states.md): the extremal states $\mu^\pm$

## Proof depends on

- [Aizenman–Wehr rounding of the random-field Ising magnetization in d ≤ 2](aizenman-wehr-rounding-of-the-rfim-magnetization.md): the differentiability of the free energy, and the restriction of the volume-averaged magnetization of every Gibbs state to its one-sided derivatives
- [FKG monotonicity and extremal plus/minus states of the RFIM](rfim-fkg-monotonicity-and-plus-minus-states.md): the bracketing of every Gibbs state between $\mu^-$ and $\mu^+$, and uniqueness when their mean magnetization difference vanishes; the passage from volume averages of $\mu^+(\sigma_x) - \mu^-(\sigma_x)$ to $\mathbb E[\mu^+(\sigma_0) - \mu^-(\sigma_0)]$ uses the translation covariance $\mu^\pm_{\beta, B + \epsilon\, T_x h}(\sigma_0) = \mu^\pm_{\beta, B + \epsilon h}(\sigma_x)$ of the extremal states and the source's (3.9)

## Remarks

The source's claims beyond the statement above. "For RFIM, $M = 0$ (the continuity of the thermodynamic magnetization) has the stronger implication that the Gibbs state is unique for almost every realization of $\{\eta_x\}$, at the corresponding values of $(T, h, \epsilon)$—see discussion below." (§2). "In RFIM the Fortuin–Kasteleyn–Ginibre (FKG) inequality [18] is satisfied for an arbitrary field configuration $\{\eta_x\}$. The ensuing domination arguments show that in the partial order of the Gibbs measures by the expectation values of "monotone" functions there is a pair forming the "lowest" and the "highest" states (constructed by taking the infinite-volume limit of the system with uniform $-1$, or $+1$, boundary conditions) for which the differences in (4.2) are all nonnegative. Under these conditions, (4.2) implies that if $M\{T, h, \epsilon\} = 0$ then for "typical" random couplings the Gibbs state is unique." (§4b, sketch of the argument). "One could also ask whether it is true that for each "typical" $\eta$ there are no exceptional values of $\{T, h\}$ (which would have to form a random set, dense in some nonrandom region) at which there is more than one state. Equation (4.2) does not quite rule that out, though it does imply that differences can occur at no more than zero fractions of the volume." (§4b). The ferromagnetic condition $J_z \ge 0$ is stated with "(that condition is not relevant for the main result, though it does play a role in the translation of the lack of discontinuity in the magnetization to a statement on the uniqueness of the Gibbs state)" (§2).

## Sources

- M. Aizenman and J. Wehr, "Rounding effects of quenched randomness on first-order phase transitions", *Communications in Mathematical Physics* 130 (1990), 489–528, [doi:10.1007/BF02096933](https://doi.org/10.1007/BF02096933): §2 ((2.1)–(2.2) and Remark 2, pp. 493–494) and §4b (Corollaries 4.2 and 4.3 and the sketch of the argument, p. 500). The source states Corollary 4.3 for the $d \le 2$ ferromagnetic Ising model "satisfying the conditions specified in Theorem 4.1, at each $\{T, h, \epsilon \ne 0\}$", for $\nu$-almost every realization of the random couplings; this page states it for nearest-neighbor couplings at $T = 1/\beta > 0$.
- M. Aizenman and J. Wehr, "Rounding of first-order phase transitions in systems with quenched disorder", *Physical Review Letters* 62 (1989), 2503–2506, [doi:10.1103/PhysRevLett.62.2503](https://doi.org/10.1103/PhysRevLett.62.2503), the announcement of these results. It was not read.
- A. Bovier, *Statistical Mechanics of Disordered Systems: A Mathematical Perspective*, Cambridge University Press, 2006, Chapter 7, [doi:10.1017/CBO9780511616808](https://doi.org/10.1017/CBO9780511616808), which the replaced page cited at Theorem 7.3.1. It was not read.
