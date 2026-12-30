# Aldous: critical Galton-Watson trees converge to the Brownian continuum random tree

Critical Galton–Watson trees conditioned to have $n$ vertices, with distances rescaled by $\sigma/\sqrt n$, converge to the Brownian continuum random tree.

**Theorem (Aldous).** Let $\mu$ be an offspring distribution on $\{0,1,2,\dots\}$ with mean $1$ and variance $\sigma^2\in(0,\infty)$, and for $n$ such that the event has positive probability let $T_n$ be a Galton–Watson tree with offspring law $\mu$ conditioned to have exactly $n$ vertices. Let $C_n:[0,2n-2]\to[0,\infty)$ be its contour function, extended by linear interpolation. Then

$$\Bigl(\frac{\sigma}{\sqrt n}\,C_n(2(n-1)s)\Bigr)_{0\le s\le1}\xrightarrow{d}(2\mathbf e_s)_{0\le s\le1}$$

in $C([0,1])$, where $\mathbf e$ is the normalized Brownian excursion. Consequently the metric space $(T_n,\tfrac{\sigma}{\sqrt n}d_{\mathrm{gr}})$ converges in distribution in the Gromov–Hausdorff topology to the Brownian continuum random tree $\mathcal T_{2\mathbf e}$ coded by $2\mathbf e$.

## Expansion

Encode the tree by its Lukasiewicz path and contour function, and express conditioning on size through the cyclic lemma. Prove convergence of the conditioned Lukasiewicz path to a Brownian excursion via a local limit theorem and absolute continuity on initial segments. Transfer to the height and contour processes by showing they are asymptotically proportional to the Lukasiewicz path. Define real trees coded by excursions and deduce Gromov-Hausdorff convergence from uniform convergence of contour functions.

## Depends on

- [Labelled Galton–Watson trees and projection to generation counts](../galton-watson-process/ulam-harris-labelled-galton-watson-trees-and-pro.md)
- [Standard normalized Brownian excursion](../../stochastic-calculus/one-dimensional-diffusions/persistence-and-brownian-functionals/brownian-excursion-meander-and-airy-area/normalized-brownian-excursion.md)

## Proof depends on

- [Labelled Galton–Watson trees and projection to generation counts](../galton-watson-process/ulam-harris-labelled-galton-watson-trees-and-pro.md)
- [Williams's characterisation of Itô's Brownian excursion measure](../../stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/williams-characterisation-of-the-brownian-excursion-law.md)

## Sources

- D. Aldous, The continuum random tree III, Annals of Probability 21 (1993), 248-289, <https://doi.org/10.1214/aop/1176989404>.
