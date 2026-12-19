# Pairing the coarse-grained weights under time reversal

Reversing time matches each rectangle of the coarse graining with the rectangle on which the entropy production has the opposite sign, and the ratio of their weights is the phase-space contraction, up to a bounded factor.

**Lemma.** Let $(M, \Phi, i)$ be a [time-reversible dissipative transitive Anosov system](time-reversible-anosov-nonequilibrium-steady-state.md), let $\mathcal E$ be a [time-reversible Markov pavement](time-reversible-markov-pavement-and-symbolic-code.md), and let $\mu_{T,\tau}$ be the [coarse-grained approximants](srb-measure-as-a-short-range-gibbs-state.md) it gives, with the points $x_q$ of the refined pavement $\mathcal E_T$ chosen so that the point of $iE_q$ is $i x_q$, which is possible because $i\mathcal E_T = \mathcal E_T$ and any point of a rectangle may serve. Write $I_{p,\delta} = [p - \delta, p + \delta]$, and let $p^*$ be as in [the large deviations of the entropy production](large-deviations-of-the-coded-entropy-production.md). With $B$ the bound on the ratio of the sines of the angles, put $b = (\log B)/\langle\sigma\rangle_+$. Then for every $T \ge \tau/2$ and every $p$, $\delta$ with $I_{p,\delta} \subseteq (-p^*, p^*)$ and $\tau$ large enough that $\delta + b/\tau < p^* - p$,

$$
p - \delta - \frac{b}{\tau} \;\le\; \frac{1}{\langle\sigma\rangle_+\, \tau}\,
\log \frac{\mu_{T,\tau}\big(\{\,p_\tau \in I_{p,\delta}\,\}\big)}{\mu_{T,\tau}\big(\{\,p_\tau \in -I_{p,\delta}\,\}\big)} \;\le\; p + \delta + \frac{b}{\tau} .
$$

The rectangles of $\mathcal E_T$ whose point has $p_\tau \in -I_{p,\delta}$ are the images under $i$ of those whose point has $p_\tau \in I_{p,\delta}$, because $p_\tau(ix) = -p_\tau(x)$ and the refined pavement and its chosen points are carried to themselves by $i$. The weight of the image is $\Lambda_{u,\tau}(ix_q)^{-1} = \Lambda_{s,\tau}(x_q)$, so each term of the numerator is paired with a term of the denominator in the ratio $\Lambda_{u,\tau}(x_q)^{-1}\Lambda_{s,\tau}(x_q)^{-1}$, which is $\Lambda_\tau(x_q)^{-1}$ up to the bounded factor of the sines of the angles; and $(\langle\sigma\rangle_+\tau)^{-1}\log\Lambda_\tau(x_q)^{-1}$ lies in $I_{p,\delta}$ by the constraint on the terms kept.

## Depends on

- [Time-reversible Anosov dynamical system and entropy production rate](time-reversible-anosov-nonequilibrium-steady-state.md)
- [A time-reversible Markov pavement and its symbolic code](time-reversible-markov-pavement-and-symbolic-code.md)
- [The steady state as a short-range Gibbs state on the code](srb-measure-as-a-short-range-gibbs-state.md)
- [Large deviations of the entropy production of the coded chain](large-deviations-of-the-coded-entropy-production.md)

## Proof depends on

- [Time reversal exchanges the stable and unstable Jacobians](time-reversal-exchanges-the-jacobians.md)

## Sources

- G. Gallavotti, "Reversible Anosov diffeomorphisms and large deviations", *Mathematical Physics Electronic Journal* 1 (1995), no. 1, 12 pp., accepted 3 May 1995; numbering of arXiv:chao-dyn/9501011v1: §3, Lemma 2 and equation (3.8), and §4, the choice of the centres of the rectangles of $\mathcal E_T$ after Lemma 3 and equations (4.1) and (4.2) with the paragraph that follows them, which the paper calls the only step not already in the literature. That paragraph writes the constant as $(\langle\sigma\rangle_+\tau)^{-1}\log B$, where the bound of (3.8) it establishes is $b/\tau$ with the $b$ above.
- G. Gallavotti and E. G. D. Cohen, "Dynamical ensembles in stationary states", *Journal of Statistical Physics* 80 (1995), 931–970, [doi:10.1007/BF02179860](https://doi.org/10.1007/BF02179860); numbering of arXiv:chao-dyn/9501015v1: §7, equations (7.4)–(7.6) and the paragraphs that follow, the same pairing in the form first published.
