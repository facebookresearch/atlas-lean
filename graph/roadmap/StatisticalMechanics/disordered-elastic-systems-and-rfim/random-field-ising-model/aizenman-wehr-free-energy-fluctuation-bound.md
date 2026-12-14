# Aizenman–Wehr free-energy fluctuation lower bound

If the random-field Ising model has distinct infinite-volume plus and minus states with positive mean magnetization gap $m_* > 0$, then the finite-volume free-energy difference between plus and minus boundary conditions fluctuates on the bulk scale $\Omega(L^{d/2})$.

Let $d \ge 1$, $\beta > 0$, $J > 0$, $\epsilon > 0$, and let $h = (h_x)_{x \in \mathbb{Z}^d}$ be i.i.d. random fields with finite second moment $\mathbb{E}[h_0^2] < \infty$ and non-degenerate continuous (or symmetric) law. For a box $\Lambda_L = \{1, \dots, L\}^d$, define the *finite-volume free-energy difference* between plus and minus boundary conditions

$$
G_{\Lambda_L}(h) := \frac{1}{\beta} \log \frac{Z_{\Lambda_L, \beta, \epsilon h}^{+}}{Z_{\Lambda_L, \beta, \epsilon h}^{-}},
$$

and let $F_{\Lambda_L}^{\mathrm{cond}}(h) := \mathbb{E}\bigl[G_{\Lambda_L}(h) \mid \mathcal{F}_{\Lambda_L}\bigr]$ (or more generally the conditional expectation of the limiting infinite-volume free-energy shift $G_{\Lambda_L}^{\infty}(h)$ constructed from the infinite-volume plus and minus Gibbs states over the external fields $h_{\Lambda_L^c}$ outside $\Lambda_L$, keeping only the dependence on $h_{\Lambda_L}$).

**Lemma (Aizenman–Wehr, 1990, §§4–5).**

1. (Surface-area deterministic upper bound.) For every realization $h \in \mathbb{R}^{\mathbb{Z}^d}$ and every box $\Lambda_L$, changing boundary spins from $+$ to $-$ alters only the $|\partial_e \Lambda_L| = 2 d L^{d-1}$ boundary bonds, so

$$
\bigl|G_{\Lambda_L}(h)\bigr| \le 2 J |\partial_e \Lambda_L| = 4 d J L^{d-1},
\qquad
\text{and}
\qquad
\bigl|F_{\Lambda_L}^{\mathrm{cond}}(h)\bigr| \le 4 d J L^{d-1}.
$$

2. (Martingale-difference derivative and bulk fluctuation lower bound.) Define the mean magnetization gap

$$
m_* := \mathbb{E}\bigl[\mu_{\beta, \epsilon h}^{+}(\sigma_0) - \mu_{\beta, \epsilon h}^{-}(\sigma_0)\bigr] \ge 0.
$$

For each site $x \in \Lambda_L$, the sensitivity of $G_{\Lambda_L}^{\infty}(h)$ to the single-site field $h_x$ is $\frac{\partial G_{\Lambda_L}^{\infty}}{\partial h_x} = \epsilon\bigl(\mu_{\beta, \epsilon h}^{+}(\sigma_x) - \mu_{\beta, \epsilon h}^{-}(\sigma_x)\bigr) \ge 0$ by FKG monotonicity. Decomposing $F_{\Lambda_L}^{\mathrm{cond}}(h) - \mathbb{E}[F_{\Lambda_L}^{\mathrm{cond}}(h)]$ as a sum of martingale differences over $x \in \Lambda_L$, if $m_* > 0$ then there exists a constant $b = b(\epsilon, \nu, m_*) > 0$ such that for all $t \in \mathbb{R}$,

$$
\liminf_{L \to \infty} \mathbb{E}\biggl[\exp\biggl(t\, \frac{F_{\Lambda_L}^{\mathrm{cond}}(h) - \mathbb{E}[F_{\Lambda_L}^{\mathrm{cond}}(h)]}{L^{d/2}}\biggr)\biggr] \ge \exp\Bigl(\frac{b^2 t^2}{2}\Bigr)
$$

(in particular, the rescaled fluctuation $L^{-d/2}(F_{\Lambda_L}^{\mathrm{cond}} - \mathbb{E}[F_{\Lambda_L}^{\mathrm{cond}}])$ has a non-degenerate Gaussian lower bound in distribution, hence diverges in $L^1$ at rate $\Omega(L^{d/2})$).

## Depends on

- [Random-field Ising model Hamiltonian and Gibbs specification](random-field-ising-hamiltonian-and-gibbs-measure.md): finite-volume RFIM partition functions $Z_{\Lambda, \beta, \epsilon h}^{\pm}$
- [FKG monotonicity and extremal plus/minus states of the RFIM](rfim-fkg-monotonicity-and-plus-minus-states.md): FKG monotonicity ensuring $\mu^+(\sigma_x) - \mu^-(\sigma_x) \ge 0$
- [Imry–Ma domain energy-balance argument](../elastic-interfaces-and-imry-ma/imry-ma-domain-energy-argument.md): surface vs bulk scaling comparison $L^{d-1}$ vs $L^{d/2}$

## Proof depends on

- [FKG monotonicity and extremal plus/minus states of the RFIM](rfim-fkg-monotonicity-and-plus-minus-states.md): sign-definite derivative $\partial G / \partial h_x \ge 0$ via FKG ordering
- [Martingales, submartingales and supermartingales](../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md): martingale-difference decomposition with respect to site-by-site field revelations

## Sources

- M. Aizenman and J. Wehr, "Rounding effects of quenched randomness on first-order phase transitions", *Communications in Mathematical Physics* 130 (1990), 489–528, Propositions 4.1, 4.2, and Lemma 5.1, [doi:10.1007/BF02096933](https://doi.org/10.1007/BF02096933).
- A. Bovier, *Statistical Mechanics of Disordered Systems: A Mathematical Perspective*, Cambridge University Press, 2006, Chapter 7, §7.3, [doi:10.1017/CBO9780511616808](https://doi.org/10.1017/CBO9780511616808).
