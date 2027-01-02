# Aizenman–Wehr uniqueness of random-field Ising Gibbs states in d ≤ 2

In one and two dimensions, the nearest-neighbor Ising model in an i.i.d. field satisfying the moment and variance assumptions below, at any nonzero strength, has, at each positive temperature and uniform field, a unique Gibbs state for almost every realization of the field.

Let $d \in \{1, 2\}$, $\beta > 0$, $J > 0$ and $\epsilon > 0$, and let $h = (h_x)_{x \in \mathbb{Z}^d}$ be i.i.d. real random variables with

$$
\mathbb{E}[h_0] = 0, \qquad \mathbb{E}[h_0^2] = 1, \qquad \mathbb{E}\bigl[e^{s h_0}\bigr] < \infty \quad \text{for all } s \in \mathbb{R}.
$$

For a uniform field $B \in \mathbb{R}$, the *random-field Ising model at $(\beta, J, B + \epsilon h)$* is the [random-field Ising specification](random-field-ising-hamiltonian-and-gibbs-measure.md) with the site fields $\epsilon h_x$ replaced by $B + \epsilon h_x$.

**Theorem (Aizenman–Wehr, 1990, Corollary 4.3).** For every $B \in \mathbb R$, for $\mathbb P$-almost every $h$ the random-field Ising model at $(\beta, J, B + \epsilon h)$ has exactly one DLR Gibbs state. In particular its extremal states coincide, $\mu^+_{\beta, B + \epsilon h} = \mu^-_{\beta, B + \epsilon h}$.

**Finite-variance extension to prove.** Fix $d \in \{1, 2\}$, $\beta > 0$, $J > 0$ and $\epsilon > 0$, and let the fields $h_x$ be i.i.d. with a non-degenerate continuous law and finite second moment, without assuming exponential moments. Show that at $B = 0$ the plus and minus states coincide, $\mu^+_{\beta, \epsilon h} = \mu^-_{\beta, \epsilon h}$, for $\mathbb P$-almost every $h$, so that the DLR Gibbs state is almost surely unique.

**Every non-degenerate finite-variance law, to prove.** For the same nearest-neighbor model, let the fields $h_x$ be i.i.d. with any non-degenerate law of finite second moment; neither continuity nor exponential moments are assumed. Show that for each fixed $d \in \{1, 2\}$, $\beta > 0$, $J > 0$ and $\epsilon > 0$ the DLR Gibbs state at $B = 0$ is almost surely unique.

A broader task is to determine which regularity assumptions suffice for translation-invariant finite-range ferromagnetic interactions, with continuous or with non-degenerate finite-variance field laws.

## Depends on

- [Random-field Ising model Hamiltonian and Gibbs specification](random-field-ising-hamiltonian-and-gibbs-measure.md): the specification and its DLR Gibbs states
- [FKG monotonicity and extremal plus/minus states of the RFIM](rfim-fkg-monotonicity-and-plus-minus-states.md): the extremal states $\mu^\pm$

## Proof depends on

- [Aizenman–Wehr rounding of the random-field Ising magnetization in d ≤ 2](aizenman-wehr-rounding-of-the-rfim-magnetization.md): the differentiability of the free energy, and the restriction of the volume-averaged magnetization of every Gibbs state to its one-sided derivatives
- [FKG monotonicity and extremal plus/minus states of the RFIM](rfim-fkg-monotonicity-and-plus-minus-states.md): the bracketing of every Gibbs state between $\mu^-$ and $\mu^+$, and uniqueness when their mean magnetization difference vanishes; the passage from volume averages of $\mu^+(\sigma_x) - \mu^-(\sigma_x)$ to $\mathbb E[\mu^+(\sigma_0) - \mu^-(\sigma_0)]$ uses the translation covariance $\mu^\pm_{\beta, B + \epsilon\, T_x h}(\sigma_0) = \mu^\pm_{\beta, B + \epsilon h}(\sigma_x)$ of the extremal states and the source's (3.9)

## Remarks

The source's claims beyond the statement above. In this remark $\eta$ is the field, $h$ the uniform field and $M$ half the jump of the one-sided derivatives of the free energy, as in the source. For the random-field Ising model $M = 0$, the continuity of the thermodynamic magnetization, implies more: at the given $(T, h, \epsilon)$ the Gibbs state is unique for almost every realization of $\eta$ (§2). The argument is sketched in §4b: the FKG inequality holds for every field configuration, so that among the Gibbs measures, ordered by the expectations of increasing functions, there are a lowest and a highest state, the infinite-volume limits with uniform $-1$ and $+1$ boundary conditions; the differences in (4.2) between these two are all nonnegative, and (4.2) with $M(T, h, \epsilon) = 0$ then makes the state unique for typical $\eta$. The source leaves open whether for a typical $\eta$ there can be exceptional values of $(T, h)$ with more than one state; they would have to form a random set, dense in some nonrandom region. Equation (4.2) does not rule them out, but it shows that the states can differ on at most a zero fraction of the volume (§4b). The ferromagnetic condition $J_z \ge 0$ is not needed for the main result; it is used in passing from the continuity of the magnetization to the uniqueness of the Gibbs state (§2).

## Sources

- M. Aizenman and J. Wehr, "Rounding effects of quenched randomness on first-order phase transitions", *Communications in Mathematical Physics* 130 (1990), 489–528, [doi:10.1007/BF02096933](https://doi.org/10.1007/BF02096933): §2 ((2.1)–(2.2) and Remark 2, pp. 493–494) and §4b (Corollaries 4.2 and 4.3 and the sketch of the argument, p. 500). Corollary 4.3 gives almost-sure uniqueness for each fixed parameter choice $(T, h, \epsilon)$ with $\epsilon \ne 0$, for the ferromagnetic Ising model in $d \le 2$ under the conditions of Theorem 4.1; this page states it for nearest-neighbor couplings at $T = 1/\beta > 0$.
- M. Aizenman and J. Wehr, "Rounding of first-order phase transitions in systems with quenched disorder", *Physical Review Letters* 62 (1989), 2503–2506, [doi:10.1103/PhysRevLett.62.2503](https://doi.org/10.1103/PhysRevLett.62.2503), the announcement of these results. It was not read.
- A. Bovier, *Statistical Mechanics of Disordered Systems: A Mathematical Perspective*, Cambridge University Press, 2006, Chapter 7, [doi:10.1017/CBO9780511616808](https://doi.org/10.1017/CBO9780511616808). It was not read.
