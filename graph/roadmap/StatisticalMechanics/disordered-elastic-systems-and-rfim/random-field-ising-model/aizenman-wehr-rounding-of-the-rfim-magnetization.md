# Aizenman–Wehr rounding of the random-field Ising magnetization in d ≤ 2

In one and two dimensions, an i.i.d. field satisfying the moment and variance assumptions below, at any nonzero strength, makes the quenched free energy of the nearest-neighbor Ising model differentiable in the uniform field, so that the magnetization has no jump.

Let $d \in \{1, 2\}$, $\beta > 0$, $J > 0$ and $\epsilon > 0$, and let $h = (h_x)_{x \in \mathbb{Z}^d}$ be i.i.d. real random variables with

$$
\mathbb{E}[h_0] = 0, \qquad \mathbb{E}[h_0^2] = 1, \qquad \mathbb{E}\bigl[e^{s h_0}\bigr] < \infty \quad \text{for all } s \in \mathbb{R}.
$$

For a uniform field $B \in \mathbb{R}$, the *random-field Ising model at $(\beta, J, B + \epsilon h)$* is the [random-field Ising specification](random-field-ising-hamiltonian-and-gibbs-measure.md) with the site fields $\epsilon h_x$ replaced by $B + \epsilon h_x$. Let $\Lambda_L = \{-L, \dots, L\}^d$, and let

$$
Z_L(B; h) = \sum_{\sigma \in \{-1, +1\}^{\Lambda_L}} \exp\Bigl(\beta J \sum_{\{x, y\} \subset \Lambda_L,\ \|x - y\|_1 = 1} \sigma_x \sigma_y + \beta \sum_{x \in \Lambda_L} (B + \epsilon h_x)\, \sigma_x\Bigr)
$$

be its partition function in $\Lambda_L$ with free boundary condition.

**Theorem (Aizenman–Wehr).**

1. (Free energy.) There are an event $\mathcal N$ of probability one and a function $f(B)$, which does not depend on $h$, such that for every $h \in \mathcal N$ and every $B \in \mathbb R$

    $$\lim_{L \to \infty} \frac{1}{\beta |\Lambda_L|} \log Z_L(B; h) = f(B),$$

    and $f$ is convex in $B$, with one-sided derivatives $\partial_B^- f(B) \le \partial_B^+ f(B)$.

2. (Gibbs states and the derivatives of $f$.) For every $h \in \mathcal N$, every $B \in \mathbb R$ and every DLR Gibbs state $\mu$ of the random-field Ising model at $(\beta, J, B + \epsilon h)$, every accumulation point of $\frac{1}{|\Lambda_L|} \sum_{x \in \Lambda_L} \mu(\sigma_x)$ as $L \to \infty$ lies in $[\partial_B^- f(B), \partial_B^+ f(B)]$.

3. (Rounding.) For every $B \in \mathbb R$, $f$ is differentiable at $B$: $\partial_B^- f(B) = \partial_B^+ f(B)$.

**Finite-variance extension to prove.** Let $d \in \{1, 2\}$, $\beta > 0$, $J > 0$ and $\epsilon > 0$, and let the fields $h_x$ be i.i.d. with a non-degenerate continuous law and finite second moment, without assuming exponential moments. Show that the limit $f$ of item 1 exists here too, that it is continuously differentiable at $B = 0$, and that

$$
\partial_B^+ f(0) - \partial_B^- f(0) = \mathbb{E}\bigl[\mu^+_{\beta, \epsilon h}(\sigma_0) - \mu^-_{\beta, \epsilon h}(\sigma_0)\bigr] = 0,
$$

where $\mu^\pm_{\beta, \epsilon h}$ are the extremal states for the site fields $\epsilon h_x$.

## Depends on

- [Random-field Ising model Hamiltonian and Gibbs specification](random-field-ising-hamiltonian-and-gibbs-measure.md): the specification and its DLR Gibbs states

## Proof depends on

- [FKG monotonicity and extremal plus/minus states of the RFIM](rfim-fkg-monotonicity-and-plus-minus-states.md): the extremal states $\mu^\pm$, whose half magnetization gap, conditionally averaged and multiplied by $\epsilon$, gives the derivative in the Expansion
- [Aizenman–Wehr free-energy fluctuation lower bound](aizenman-wehr-free-energy-fluctuation-bound.md): the surface bound and the bulk Gaussian lower bound, whose conflict in $d \le 2$ forces item 3 when the shifted law of $h_0 + B/\epsilon$ is covered by the lemma (continuous or symmetric); in the other cases item 3 rests on the variance bound $\gamma_\nu$ of item (4) of the Expansion

## Expansion

Break into, following §§3, 5 and 6 and Appendices II and III of the source: (1) items 1 and 2, the source's Proposition 3.1 for this model, from the strong law of large numbers and the block decomposition outlined after it; (2) the fluctuating quantity $\tilde G_\Lambda$ of §5 (Propositions 5.1 and 5.2): its derivative $\partial \tilde G_\Lambda / \partial h_x = \epsilon\, \mathbb E(\tau_x \mid h_\Lambda)$, with $\tau_x$ half the difference of the plus and minus magnetizations at $x$, (5.13), translation covariant, and $\mathbb E \tau_0 = M$, half the jump of the one-sided derivatives of $f$, and its uniform bound $|\tilde G_\Lambda| \le A \sqrt{|\Lambda|}$ in $d \le 2$, (5.17); (3) Proposition 6.1, the Gaussian lower bound (6.7) on the moment generating function of $\tilde G_\Lambda / \sqrt{|\Lambda|}$, from Lemma 6.2 and the general criteria of Appendix II; (4) since $\tau_0$ is nonnegative by FKG, the fluctuating free energy $\tilde G_\Lambda$ is nondecreasing in $h_0$ for this model, which allows the replacement of $\theta_\nu$ by the variance lower bound $\gamma_\nu$ of Appendix III in (6.6)–(6.7) (§6), which by Proposition A.3.2 iii vanishes at $T > 0$ only at $M = 0$ when the field law is not concentrated at a single point, and the contradiction between (6.7) and the bound (6.8) at large $t$.

For the finite-variance extension let $F_L$ be the conditional free-energy difference between plus and minus boundary conditions for a box of side $L$, given the fields in the box, as in the [free-energy fluctuation lower bound](aizenman-wehr-free-energy-fluctuation-bound.md), where it is written $F_{\Lambda_L}^{\mathrm{cond}}$. The two estimates there hold for non-degenerate continuous laws with finite second moment. Construct the translation-covariant joint law of the field and the extremal states, and the corresponding free-energy shifts. If the mean gap $m_* = \mathbb{E}[\mu^+_{\beta, \epsilon h}(\sigma_0) - \mu^-_{\beta, \epsilon h}(\sigma_0)]$ were positive, the moment generating function of $(F_L - \mathbb{E} F_L)/L^{d/2}$ would be bounded below by $e^{b^2 t^2/2}$ in the limit $L \to \infty$, with some $b > 0$. But $|F_L| \le 4 d J L^{d-1}$. In $d = 1$ this quotient tends to zero, and its moment generating function to one. In $d = 2$ the bound gives $|F_L|/L \le 8J$, hence at most $16J$ for the centred quotient, so the logarithm of its moment generating function is at most $16 J |t|$, which is less than $b^2 t^2/2$ for large $|t|$. Hence $m_* = 0$.

## Remarks

The source's claims beyond the statement above. Without randomness, at $\epsilon = 0$ and sufficiently low temperature, the models of §2 have first-order phase transitions: the magnetization jumps as a function of the uniform field at field zero, in dimensions $d > 1$ for the source's case a, the random-field Ising model, and in dimensions $d > 2$ for its case b (§2). For the general systems of §3, if the free energy $F$ is differentiable in a parameter $h_\alpha$, then all Gibbs measures give the same mean density of the conjugate observable $g_{\alpha,x}$, by (3.5); if it is not, the system has a first-order phase transition (§3). For these systems Theorem 4.1 assumes that the law $\nu$ of the random parameters is absolutely continuous with respect to Lebesgue measure; for $T > 0$ it is enough that $\nu$ has no isolated point masses (§4a). In $d = 2$ the bounds (6.7) and (5.17) contradict each other for large enough $t$ unless $\theta_\nu(M, T/\epsilon) = 0$ and, where it applies, $\gamma_\nu(M, T/\epsilon) = 0$ (§6).

## Sources

- M. Aizenman and J. Wehr, "Rounding effects of quenched randomness on first-order phase transitions", *Communications in Mathematical Physics* 130 (1990), 489–528, [doi:10.1007/BF02096933](https://doi.org/10.1007/BF02096933): §2 ((2.1) and the random-field Ising model (2.2), pp. 493–494), §3 (Proposition 3.1 and (3.6), pp. 496–497), §4a (Theorem 4.1, pp. 499–500; Theorem 4.1 permits discrete fields here at positive temperature, since for the ferromagnetic Ising and Potts models with random fields or random couplings (4.1) needs no continuity of their distribution at $T > 0$) and §§5–6 (the proof, pp. 503–510). The source writes the random-field Ising Hamiltonian as $H(\sigma) = -\frac12 \sum_{x,y} J_{x-y}\, \sigma_x \sigma_y - \sum_x (h + \epsilon \eta_x)\, \sigma_x$ with i.i.d. $\eta_x$ satisfying (2.1), and its free energy as $F = \lim -\frac{T}{|\Lambda|} \ln Z_\Lambda$, concave in $h$; the $f$ above is $-F$ for nearest-neighbor couplings $J$, so that item 2 is (3.5) and item 3 is (4.1), $M(T, h, \epsilon) = 0$, with $M$ the half-jump (3.6) of the one-sided derivatives.
