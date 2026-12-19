# Aizenman–Wehr rounding of the random-field Ising magnetization in d ≤ 2

In one and two dimensions, any nonzero strength of an i.i.d. random field makes the quenched free energy of the nearest-neighbor Ising model differentiable in the uniform field, so that the magnetization has no jump.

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

## Depends on

- [Random-field Ising model Hamiltonian and Gibbs specification](random-field-ising-hamiltonian-and-gibbs-measure.md): the specification and its DLR Gibbs states

## Proof depends on

- [FKG monotonicity and extremal plus/minus states of the RFIM](rfim-fkg-monotonicity-and-plus-minus-states.md): the extremal states $\mu^\pm$, whose magnetization difference is the derivative of the fluctuating free-energy difference
- [Aizenman–Wehr free-energy fluctuation lower bound](aizenman-wehr-free-energy-fluctuation-bound.md): the surface bound and the bulk Gaussian lower bound, whose conflict in $d \le 2$ forces item 3 for the field laws the lemma covers (continuous or symmetric); for the other laws allowed above, item 3 rests on the variance bound $\gamma_\nu$ of item (4) of the Expansion

## Expansion

Break into, following §§3, 5 and 6 and Appendices II and III of the source: (1) items 1 and 2, the source's Proposition 3.1 for this model, from the strong law of large numbers and the block decomposition outlined after it; (2) the fluctuating quantity $\tilde G_\Lambda$ of §5 (Propositions 5.1 and 5.2): its derivative $\partial \tilde G_\Lambda / \partial h_x = \epsilon\, \mathbb E(\tau_x \mid h_\Lambda)$, with $\tau_x$ half the difference of the plus and minus magnetizations at $x$, (5.13), translation covariant, and $\mathbb E \tau_0 = M$, half the jump of the one-sided derivatives of $f$, and its uniform bound $|\tilde G_\Lambda| \le A \sqrt{|\Lambda|}$ in $d \le 2$, (5.17); (3) Proposition 6.1, the Gaussian lower bound (6.7) on the moment generating function of $\tilde G_\Lambda / \sqrt{|\Lambda|}$, from Lemma 6.2 and the general criteria of Appendix II; (4) since $\tau_0$ is monotone in $h_0$ for this model, the replacement of $\theta_\nu$ by the variance lower bound $\gamma_\nu$ of Appendix III in (6.6)–(6.7) (§6), which by Proposition A.3.2 iii vanishes at $T > 0$ only at $M = 0$ when the field law is not concentrated at a single point, and the contradiction between (6.7) and the bound (6.8) at large $t$.

## Remarks

The source's claims beyond the statement above. "At $\epsilon = 0$ (no randomness) the above models exhibit first-order phase transitions manifested in the discontinuity of the magnetization as a function of $h$ at $h = 0$ (in dimensions $d > 1$ for case a, and $d > 2$ for case b)." (§2), where case a is the random-field Ising model. "If $F$ is differentiable in $h_\alpha$ then, by (3.5), all the Gibbs measures agree on the mean density of $g_{\alpha,x}$. If not, then the system exhibits a first-order phase transition." (§3). For the general systems of §3, Theorem 4.1 holds "provided $\nu(d\eta_\alpha)$ is absolutely continuous with respect to the Lebesgue measure. For $T > 0$ (4.1) holds under the weaker assumption that $\nu$ has no isolated point masses." (§4a). "In $d = 2$ dimensions (6.7) is inconsistent with (5.17) unless $\theta_\nu(M, T/\epsilon) = 0$ (and—when applicable—$\gamma_\nu(M, T/\epsilon) = 0$), with the contradiction arising at sufficiently high values of $t$." (§6).

## Sources

- M. Aizenman and J. Wehr, "Rounding effects of quenched randomness on first-order phase transitions", *Communications in Mathematical Physics* 130 (1990), 489–528, [doi:10.1007/BF02096933](https://doi.org/10.1007/BF02096933): §2 ((2.1) and the random-field Ising model (2.2), pp. 493–494), §3 (Proposition 3.1 and (3.6), pp. 496–497), §4a (Theorem 4.1, pp. 499–500: "In case of the Ising and Potts ferromagnetic RF and RB models, no continuity assumption on the random fields'/couplings' distribution is required for (4.1) at $T > 0$.") and §§5–6 (the proof, pp. 503–510). The source writes the random-field Ising Hamiltonian as $H(\sigma) = -\frac12 \sum_{x,y} J_{x-y}\, \sigma_x \sigma_y - \sum_x (h + \epsilon \eta_x)\, \sigma_x$ with i.i.d. $\eta_x$ satisfying (2.1), and its free energy as $F = \lim -\frac{T}{|\Lambda|} \ln Z_\Lambda$, concave in $h$; the $f$ above is $-F$ for nearest-neighbor couplings $J$, so that item 2 is (3.5) and item 3 is (4.1), $M(T, h, \epsilon) = 0$, with $M$ the half-jump (3.6) of the one-sided derivatives.
