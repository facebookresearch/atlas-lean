# Exponential law of metastable exit times

Under Day's hypotheses below, exit times from the basin of a stable equilibrium of a small-noise diffusion, divided by their mean, converge in law to a mean-one exponential, uniformly over starting points in compact subsets of the basin.

**Theorem (exponential exit law, Day).** Let $D\subset\mathbb R^d$ be a bounded domain with $C^2$ boundary and outward normal $n$, let $b:\mathbb R^d\to\mathbb R^d$ be Lipschitz, and let $\sigma:\mathbb R^d\to\mathbb R^{d\times d}$ be Lipschitz with $\sigma\sigma^\top$ uniformly positive definite. Assume the flow of $\dot x=b(x)$ has an equilibrium $x^*\in D$ that is asymptotically stable and attracts every point of $\overline D$, and that $b(y)\cdot n(y)<0$ for every $y\in\partial D$. For $\varepsilon>0$ and $x\in D$ let $X^{\varepsilon,x}$ solve $dX_t=b(X_t)\,dt+\varepsilon\,\sigma(X_t)\,dB_t$, $X_0=x$, and let $\tau^{\varepsilon,x}=\inf\{t\ge0:X^{\varepsilon,x}_t\notin D\}$. Then $\mathbb E[\tau^{\varepsilon,x^*}]<\infty$ and, for every compact $K\subset D$ and every $s\ge0$,

$$\lim_{\varepsilon\to0}\ \sup_{x\in K}\Bigl|\Pr\bigl(\tau^{\varepsilon,x}>s\,\mathbb E[\tau^{\varepsilon,x^*}]\bigr)-e^{-s}\Bigr|=0,$$

so all starting points in $K$ share the normalizing mean $\mathbb E[\tau^{\varepsilon,x^*}]$; moreover $\mathbb E[\tau^{\varepsilon,x}]/\mathbb E[\tau^{\varepsilon,x^*}]\to1$ uniformly on $K$.

## Expansion

Use Freidlin-Wentzell large deviation estimates to show that from any point of a compact subset of the domain, the process enters a small ball around the equilibrium in a time negligible compared with the mean exit time, with probability tending to one. Deduce an approximate loss-of-memory property for the exit time started near the equilibrium, using the strong Markov property at returns to the small ball. Convert loss of memory into the exponential law by an argument on the tail function, and transfer it to all starting points of the compact set, which also gives the ratio of means.

## Depends on

- [Freidlin–Wentzell exit-time and exit-place asymptotics from a domain](../../large-deviations/multiscale-ldp-and-importance-sampling/freidlin-wentzell-small-noise-ldp/freidlin-wentzell-exit-time-and-exit-place-asymptotics.md)

## Proof depends on

- [Freidlin–Wentzell exit-time and exit-place asymptotics from a domain](../../large-deviations/multiscale-ldp-and-importance-sampling/freidlin-wentzell-small-noise-ldp/freidlin-wentzell-exit-time-and-exit-place-asymptotics.md)
- [Freidlin–Wentzell large deviation principle for small-noise diffusions](../../large-deviations/multiscale-ldp-and-importance-sampling/freidlin-wentzell-small-noise-ldp/freidlin-wentzell-ldp-for-small-noise-sdes.md)

## Sources

- M. V. Day, On the exponential exit law in the small parameter exit problem, Stochastics 8 (1983), 297-323, <https://doi.org/10.1080/17442508308833244>.
