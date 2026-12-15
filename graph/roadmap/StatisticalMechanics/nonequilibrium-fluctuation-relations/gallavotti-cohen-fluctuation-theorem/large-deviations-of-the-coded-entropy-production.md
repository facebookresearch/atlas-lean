# Large deviations of the entropy production of the coded chain

The entropy production over a window is an average of a short-range observable along the chain, so its distribution under the steady state obeys a large deviation principle with an analytic rate function.

**Lemma.** Let $(M, \Phi, i)$ be a [time-reversible dissipative transitive Anosov system](time-reversible-anosov-nonequilibrium-steady-state.md) with its entropy production $p_\tau$, and let $\mu_+$ be its SRB measure, read on the code as [a short-range Gibbs state](srb-measure-as-a-short-range-gibbs-state.md). There are a $p^* > 0$ and a function $\zeta$, real-analytic and strictly convex on $(-p^*, p^*)$, such that for every $p$ and $\delta > 0$ with $[p - \delta, p + \delta] \subseteq (-p^*, p^*)$

$$
\frac{1}{\tau}\log \mu_+\big(\{\,p_\tau \in [p - \delta, p + \delta]\,\}\big) \;\xrightarrow[\tau \to \infty]{}\; \max_{s \in [p-\delta,\, p+\delta]} \big(-\zeta(s)\big),
$$

the difference between the two sides being bounded by $D/\tau$ for a constant $D$. The function $\zeta$ is the Legendre transform of

$$
\lambda(\beta) = \lim_{\tau \to \infty}\frac{1}{\tau}\log \int e^{\tau\beta\, p_\tau}\, d\mu_+ ,
$$

which is real-analytic and strictly convex on $\mathbb R$ and asymptotically linear, with $\beta^{-1}\lambda(\beta) \to \pm p^*$ as $\beta \to \pm\infty$; and $\zeta(s) = \max_{\beta}(\beta s - \lambda(\beta))$ in the sense that $\lambda(\beta) = \max_{s \in (-p^*, p^*)}(\beta s - \zeta(s))$. Since the mean of $p_\tau$ under $\mu_+$ is $1$, the minimum of $\zeta$ is at $s = 1$, where $\zeta$ vanishes.

This is the large deviation theorem for a one-dimensional chain with a short-range interaction, applied to the observable whose window averages are $p_\tau$.

## Depends on

- [Time-reversible Anosov dynamical system and entropy production rate](time-reversible-anosov-nonequilibrium-steady-state.md)
- [The steady state as a short-range Gibbs state on the code](srb-measure-as-a-short-range-gibbs-state.md)
- [Large deviation principle for a sequence of measures](../../../Probability/large-deviations/large-deviation-principle/satisfies-ldp.md)

## Proof depends on

None.

## Sources

- G. Gallavotti, "Reversible Anosov diffeomorphisms and large deviations", *Mathematical Physics Electronic Journal* 1 (1995), no. 1, 12 pp., accepted 3 May 1995; numbering of arXiv:chao-dyn/9501011v1: §2, equations (2.3), (2.5), (2.6) and (2.7) with the sentences around them, which state the analyticity and strict convexity of $\zeta$ and of $\lambda$, the Legendre duality, the choice of $p^*$ and the $O(\tau^{-1})$ error, and §3, equations (3.1)–(3.3) for the short-range representation of the window average.
- S. Olla, ["Large deviations for Gibbs random fields"](https://doi.org/10.1007/BF00353876), *Probability Theory and Related Fields* 77 (1988), 343–357, one of the references the above gives for that theorem.
