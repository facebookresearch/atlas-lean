# Convergence of TASEP to the KPZ fixed point

Let $h^\varepsilon$ be the 1:2:3 rescaled TASEP height with initial data and height offset depending on $\varepsilon>0$, and let $h_0\in\mathrm{UC}$. Here $\mathrm{UC}$ consists of upper semicontinuous height functions on $\mathbb R$ with values in $[-\infty,\infty)$, bounded above by a linear envelope and not identically $-\infty$, with the local hypograph topology. Assume $h^\varepsilon(0,\cdot)$ converges to $h_0$ in this topology.

For any positive integer $m$ and $0<t_1<\cdots<t_m$, the vector of profiles

$$
\bigl(h^\varepsilon(t_1,\cdot),\ldots,h^\varepsilon(t_m,\cdot)\bigr)
$$

converges in distribution in $\mathrm{UC}^m$, with the product of the local hypograph topologies, to the profiles at those times of the KPZ fixed point $\mathfrak h$ with $\mathfrak h(0,\cdot)=h_0$.

Random initial profiles are also allowed: if they converge in distribution in $\mathrm{UC}$, and for each process its initial profile is independent of its evolution randomness, the limit is the KPZ fixed point started with the limiting initial law.

## Depends on

- [The 1:2:3 rescaled TASEP height function](rescaled-tasep-height.md)
- [Upper semicontinuous profiles, UC](../uc.md)
- [Local hypograph convergence on UC](../locally-ucconverges.md)
- [KPZ fixed point](../kpz-fixed-point.md)
- [Weak convergence of probability laws via bounded continuous tests](../../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Independence of sigma-algebras](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Canonical Markov law from an initial profile](../is-markov-law.md)

## Proof depends on

- [Convergence on one-time KPZ height cylinders](one-time-height-cylinders.md)
- [Spatial Hölder bound and tightness of rescaled TASEP](spatial-tightness.md)
- [KPZ fixed point](../kpz-fixed-point.md)

## Expansion

Link the locally Hölder-bounded uniformity in Proposition 3.11, the Feller-kernel limit and Chapman–Kolmogorov step in Lemma 3.10, and the upgrade from one-time laws to joint laws at finitely many times, including the independent random initial-data case.

## Sources

- K. Matetski, J. Quastel and D. Remenik, *The KPZ fixed point*, Acta Math. 227 (2021), 115–203, [DOI](https://doi.org/10.4310/ACTA.2021.v227.n1.a3), [published PDF](https://par.nsf.gov/servlets/purl/10332314); (3.1) and (3.2), p. 135, §3.1, pp. 136–138, §3.5, p. 148 for the shifted initial height profiles, and Theorem 3.13, p. 149, including its final sentence about random initial data. The convergence argument is in §3.5, pp. 147–149.
