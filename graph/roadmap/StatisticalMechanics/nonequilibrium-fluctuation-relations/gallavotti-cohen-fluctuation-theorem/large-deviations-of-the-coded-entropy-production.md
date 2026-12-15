# Large deviations of the entropy production of the coded chain

The entropy production over a window is an average of a short-range observable along the chain, so its distribution under the steady state obeys a large deviation principle with an analytic rate function.

**Lemma.** Let $(M, \Phi, i)$ be a [time-reversible dissipative transitive Anosov system](time-reversible-anosov-nonequilibrium-steady-state.md) with its entropy production $p_\tau$, and let $\mu_+$ be its SRB measure, read on the code as [a short-range Gibbs state](srb-measure-as-a-short-range-gibbs-state.md). There are a $p^* > 0$ and a function $\zeta$, real-analytic and strictly convex on $(-p^*, p^*)$, such that for every $p$ and $\delta > 0$ with $[p - \delta, p + \delta] \subseteq (-p^*, p^*)$

$$
\frac{1}{\tau}\log \mu_+\big(\{\,p_\tau \in [p - \delta, p + \delta]\,\}\big) \;\xrightarrow[\tau \to \infty]{}\; \max_{s \in [p-\delta,\, p+\delta]} \big(-\zeta(s)\big) .
$$

The function $\zeta$ is the Legendre transform of

$$
\lambda(\beta) = \lim_{\tau \to \infty}\frac{1}{\tau}\log \int e^{\tau\beta\, p_\tau}\, d\mu_+ ,
$$

which is real-analytic and strictly convex on $\mathbb R$ and asymptotically linear, with $\beta^{-1}\lambda(\beta) \to \pm p^*$ as $\beta \to \pm\infty$; and $\zeta(s) = \max_{\beta}(\beta s - \lambda(\beta))$ in the sense that $\lambda(\beta) = \max_{s \in (-p^*, p^*)}(\beta s - \zeta(s))$. Since the mean of $p_\tau$ under $\mu_+$ is $1$, the minimum of $\zeta$ is at $s = 1$, where $\zeta$ vanishes.

This is the large deviation theorem for a one-dimensional chain with a short-range interaction, applied to the observable whose window averages are $p_\tau$.

## Remarks

The source's claims beyond the statement above.

> and the difference between the r.h.s. and the l.h.s. tends to 0 bounded by $D\tau^{-1}$ for a suitable constant $D$.

— Gallavotti, numbering of arXiv:chao-dyn/9501011v1, §2, the sentence after equation (2.6); the corollary of §4 carries the same rate into the fluctuation theorem. This page states the limit alone. An interval that excludes the mean carries a factor of order $\tau^{-1/2}$ in its probability, which makes the difference of order $\tau^{-1}\log\tau$ rather than $\tau^{-1}$; nothing in this folder's route uses a rate.

## Depends on

- [Time-reversible Anosov dynamical system and entropy production rate](time-reversible-anosov-nonequilibrium-steady-state.md)
- [The steady state as a short-range Gibbs state on the code](srb-measure-as-a-short-range-gibbs-state.md)
- [Large deviation principle for a sequence of measures](../../../Probability/large-deviations/large-deviation-principle/satisfies-ldp.md)

## Proof depends on

None.

## Sources

- G. Gallavotti, "Reversible Anosov diffeomorphisms and large deviations", *Mathematical Physics Electronic Journal* 1 (1995), no. 1, 12 pp., accepted 3 May 1995; numbering of arXiv:chao-dyn/9501011v1: §2, equations (2.3), (2.5), (2.6) and (2.7) with the sentences around them, which state the analyticity and strict convexity of $\zeta$ and of $\lambda$, the Legendre duality and the choice of $p^*$, and §3, equations (3.1)–(3.3) for the short-range representation of the window average.
- O. Lanford, "Entropy and equilibrium states in classical statistical mechanics", in *Statistical Mechanics and Mathematical Problems*, Lecture Notes in Physics 20, Springer, 1973, pp. 1–113, the reference the above gives for the large deviation theorem of a one-dimensional chain with a short-range interaction.
- M. Cassandro and E. Olivieri, ["Renormalization group and analyticity in one dimension: a proof of Dobrushin's theorem"](https://doi.org/10.1007/BF01213012), *Communications in Mathematical Physics* 80 (1981), 255–269, the reference the above gives for the analyticity of $\lambda$.
