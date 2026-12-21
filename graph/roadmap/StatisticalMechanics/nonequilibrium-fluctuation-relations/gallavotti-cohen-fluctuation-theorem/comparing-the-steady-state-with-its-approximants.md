# Comparing the steady state with its coarse-grained approximants

The probability that the entropy production falls in an interval is the same under the steady state and under its coarse-grained approximants, up to a bounded factor and a widening of the interval by a multiple of the reciprocal window length.

**Lemma.** Let $(M, \Phi, i)$ be a [time-reversible dissipative transitive Anosov system](time-reversible-anosov-nonequilibrium-steady-state.md) with its entropy production $p_\tau$, let $\mu_+$ be its SRB measure and $\mu_{T,\tau}$ the [coarse-grained approximants](srb-measure-as-a-short-range-gibbs-state.md) attached to a Markov pavement. Write $I_{p,\delta} = [p - \delta, p + \delta]$. There are constants $b_3 > 0$ and $B_2 > 0$, depending on neither $p$, $\delta$, $\tau$ nor $T$, such that for every $T \ge \tau/2$

$$
B_2^{-1}\,\mu_{T,\tau}\big(\{\,p_\tau \in I_{p,\delta-2b_3/\tau}\,\}\big)
\;\le\; \mu_+\big(\{\,p_\tau \in I_{p,\delta}\,\}\big)
\;\le\; B_2\,\mu_{T,\tau}\big(\{\,p_\tau \in I_{p,\delta+2b_3/\tau}\,\}\big) .
$$

Consequently, for $I_{p,\delta}$ inside $(-p^*, p^*)$ and $\tau$ large enough that $p + \delta + 2b_3/\tau < p^*$, the quantity

$$
\frac{1}{\langle\sigma\rangle_+\tau}\log\frac{\mu_{T,\tau}\big(\{\,p_\tau \in I_{p,\delta}\,\}\big)}{\mu_{T,\tau}\big(\{\,p_\tau \in -I_{p,\delta}\,\}\big)}
$$

exceeds

$$
\frac{1}{\langle\sigma\rangle_+\tau}\log\frac{\mu_+\big(\{\,p_\tau \in I_{p,\delta - 2b_3/\tau}\,\}\big)}{\mu_+\big(\{\,p_\tau \in -I_{p,\delta + 2b_3/\tau}\,\}\big)} \;-\; \frac{2\log B_2}{\langle\sigma\rangle_+\tau}
$$

and falls below the same expression with the two widenings exchanged and $+2\log B_2/(\langle\sigma\rangle_+\tau)$ in place of the subtraction.

The window average of the observable on the code is approximated, to within $b_3 e^{-b_4 M}$, by the part of the interaction supported within $M$ of the window, which is why the interval widens by a multiple of $1/\tau$; the factor $B_2$ comes from the bounded factor in the probability of a cylinder of a one-dimensional Gibbs state with an exponentially decaying interaction.

## Depends on

- [Time-reversible Anosov dynamical system and entropy production rate](time-reversible-anosov-nonequilibrium-steady-state.md)
- [The steady state as a short-range Gibbs state on the code](srb-measure-as-a-short-range-gibbs-state.md)
- [Large deviations of the entropy production of the coded chain](large-deviations-of-the-coded-entropy-production.md)

## Proof depends on

None.

## Sources

- G. Gallavotti, "Reversible Anosov diffeomorphisms and large deviations", *Mathematical Physics Electronic Journal* 1 (1995), no. 1, 12 pp., accepted 3 May 1995; numbering of arXiv:chao-dyn/9501011v1: §3, equations (3.1)–(3.3) for the approximation of the window average, (3.4)–(3.5) for the bounded factor, (3.6) and Lemma 1 with (3.7), which that section states in the displayed two-sided form above.
