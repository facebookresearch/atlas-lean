# FKG monotonicity and extremal plus/minus states of the RFIM

Because the random fields act sitewise while nearest-neighbor couplings remain ferromagnetic, the RFIM obeys the FKG inequality for every realization $h$, yielding extremal infinite-volume states $\mu_{\beta,\epsilon h}^+$ and $\mu_{\beta,\epsilon h}^-$ that bracket every DLR Gibbs state.

Let $d \ge 1$, $\beta > 0$, $J > 0$, $\epsilon \ge 0$, and fix an arbitrary deterministic field realization $h \in \mathbb{R}^{\mathbb{Z}^d}$. Equip $\{-1, +1\}^{\mathbb{Z}^d}$ with the coordinatewise partial order $\sigma \le \sigma'$, and let $\mu_{\Lambda_n, \beta, \epsilon h}^{+}$ and $\mu_{\Lambda_n, \beta, \epsilon h}^{-}$ denote the finite-volume RFIM Gibbs measures in boxes $\Lambda_n = \{-n, \dots, n\}^d$ with all-$+1$ and all-$-1$ boundary conditions respectively.

**Theorem (FKG monotonicity and extremal DLR states for the RFIM).** For every realization $h \in \mathbb{R}^{\mathbb{Z}^d}$:

1. (FKG positive association and stochastic domination.) For every finite $\Lambda \subset \mathbb{Z}^d$ and every boundary condition $\eta$, $\mu_{\Lambda, \beta, \epsilon h}^{\eta}$ satisfies the FKG lattice condition and therefore obeys the FKG inequality: for any two bounded increasing functions $f, g$ on $\{-1, +1\}^\Lambda$, $\mu_{\Lambda, \beta, \epsilon h}^{\eta}(f g) \ge \mu_{\Lambda, \beta, \epsilon h}^{\eta}(f)\,\mu_{\Lambda, \beta, \epsilon h}^{\eta}(g)$. Moreover, if $\eta \le \eta'$ and $h \le h'$ coordinatewise, then $\mu_{\Lambda, \beta, \epsilon h}^{\eta} \preceq_{\mathrm{st}} \mu_{\Lambda, \beta, \epsilon h'}^{\eta'}$.

2. (Existence of extremal plus and minus states.) As $n \to \infty$, $\mu_{\Lambda_n, \beta, \epsilon h}^{+}$ decreases stochastically to a weak limit $\mu_{\beta, \epsilon h}^{+}$ and $\mu_{\Lambda_n, \beta, \epsilon h}^{-}$ increases stochastically to a weak limit $\mu_{\beta, \epsilon h}^{-}$. Both are DLR Gibbs states for the RFIM specification at $(\beta, J, \epsilon h)$.

3. (Bracketing and uniqueness criterion.) Every DLR Gibbs state $\mu$ at $(\beta, J, \epsilon h)$ satisfies

$$
\mu_{\beta, \epsilon h}^{-} \preceq_{\mathrm{st}} \mu \preceq_{\mathrm{st}} \mu_{\beta, \epsilon h}^{+}.
$$

Consequently, the RFIM Gibbs state at realization $h$ is unique if and only if $\mu_{\beta, \epsilon h}^{+}(\sigma_x) = \mu_{\beta, \epsilon h}^{-}(\sigma_x)$ for every $x \in \mathbb{Z}^d$; and for a stationary ergodic field distribution $\mathbb{P}$, almost-sure uniqueness holds if and only if $\mathbb{E}\bigl[\mu_{\beta, \epsilon h}^{+}(\sigma_0) - \mu_{\beta, \epsilon h}^{-}(\sigma_0)\bigr] = 0$.

## Depends on

- [Random-field Ising model Hamiltonian and Gibbs specification](random-field-ising-hamiltonian-and-gibbs-measure.md): finite-volume RFIM Gibbs measures and DLR states
- [FKG inequality](../../../Probability/correlation-inequalities/harris-fkg-bk/fkg-and-holley-inequalities/fkg-inequality.md): FKG inequality and stochastic monotonicity
- [Uniqueness of the Gibbs state](../../gibbs-states-and-phase-transitions/dlr-states-of-the-ising-model/gsi-gibbs-unique-of-phases-eq.md): equivalence of Gibbs uniqueness with equality of extremal states

## Proof depends on

- [Random-field Ising model Hamiltonian and Gibbs specification](random-field-ising-hamiltonian-and-gibbs-measure.md): ferromagnetic sign $J > 0$ of nearest-neighbor interactions in $H_{\Lambda, J, \epsilon h}^\eta$
- [FKG inequality](../../../Probability/correlation-inequalities/harris-fkg-bk/fkg-and-holley-inequalities/fkg-inequality.md): FKG inequality verifying monotonicity in box size and boundary conditions
- [Uniqueness of the Gibbs state](../../gibbs-states-and-phase-transitions/dlr-states-of-the-ising-model/gsi-gibbs-unique-of-phases-eq.md): Sandwiched DLR states coincide when single-site magnetizations match

## Sources

- A. Bovier, *Statistical Mechanics of Disordered Systems: A Mathematical Perspective*, Cambridge University Press, 2006, Chapter 7, Proposition 7.2.1, [doi:10.1017/CBO9780511616808](https://doi.org/10.1017/CBO9780511616808).
- M. Aizenman and J. Wehr, "Rounding effects of quenched randomness on first-order phase transitions", *Communications in Mathematical Physics* 130 (1990), 489–528, §2.2, [doi:10.1007/BF02096933](https://doi.org/10.1007/BF02096933).
