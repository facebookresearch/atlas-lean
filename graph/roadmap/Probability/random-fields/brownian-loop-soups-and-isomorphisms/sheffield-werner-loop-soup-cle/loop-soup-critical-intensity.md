# The exact Brownian loop-soup clustering transition

Let $D$ be a proper simply connected planar domain and let $\mathcal L$ be a [Brownian loop soup](../brownian-loop-measure-and-loop-soup.md) of intensity $\alpha=c/2>0$ times the loop measure in $D$. Form the [closures of the trace clusters](loop-soup-clusters-and-outer-boundaries.md). The threshold $c_0$ of the [clustering dichotomy in the disk](loop-soup-clustering-dichotomy.md) equals $1$, and the nonpercolating conditions hold at $c=c_0$ as well. In this normalization the corresponding loop-measure intensity is $\alpha=1/2$.

- If $\alpha>1/2$, almost surely there is exactly one cluster and its closure is $\overline D$.
- If $0<\alpha\le1/2$, almost surely there are infinitely many clusters, every cluster closure is a compact subset of $D$, and distinct cluster closures are disjoint.

The boundary assertion is about the closures of clusters, not just their constituent traces. The Annals article prints $c$ as the multiplier of the loop measure; here $c=2\alpha$ follows Lupu, so the threshold $c_0=1$ means that the actual multiplier is $1/2$.

## Depends on

- [Brownian loop measure and Brownian loop soup](../brownian-loop-measure-and-loop-soup.md)

- [Brownian loop-soup clusters and their outer boundaries](loop-soup-clusters-and-outer-boundaries.md)
- [The loop-soup clustering dichotomy before identifying the threshold](loop-soup-clustering-dichotomy.md)

## Proof depends on

- [The loop-soup clustering dichotomy before identifying the threshold](loop-soup-clustering-dichotomy.md)
- [The intensity and CLE parameter of a nonpercolating loop soup](loop-soup-cle-parameter-relation.md): use the parameter relation strictly below the initially unknown threshold before deciding its endpoint and value.
- [The restriction axioms characterize the branching-SLE laws](simple-cle-markovian-characterization.md)
- [Conformal invariance and restriction property of the Brownian loop measure](../conformal-invariance-and-restriction-of-brownian-loop-measure.md): transport the disk result to $D$.

## Expansion

For Proposition 10.3, separate the monotone coupling of the soups as $c$ increases, Harris association for the Poisson soup, and convergence of the pinned SLE excursion laws as $\kappa$ approaches its endpoint. The latter input includes positive distance from the fixed boundary segment for $\kappa\le4$; it is what rules out boundary contact at $c_0$.

For the lower bound $c_0\ge1$, the parameter relation alone is not enough. State the boundary-approach estimate of Corollary 4.5, the Brownian size functional of §11.2, and the cluster-growth control of §11.3 used when adding a small independent soup. These are distinct from the exclusion of $c_0>1$ by the range of the Markovian characterization.

## Sources

- S. Sheffield and W. Werner, *Conformal loop ensembles: the Markovian characterization and the loop-soup construction*, Ann. of Math. 176 (2012), 1827–1917, [doi:10.4007/annals.2012.176.3.8](https://doi.org/10.4007/annals.2012.176.3.8), Lemmas 9.4–9.5, Proposition 10.3 (the critical soup is nonpercolating), and Proposition 11.1 (the numerical threshold).
- T. Lupu, *Convergence of the two-dimensional random walk loop-soup clusters to CLE*, J. Eur. Math. Soc. 21 (2019), 1201–1227, [doi:10.4171/JEMS/859](https://doi.org/10.4171/JEMS/859), §1, continuum transition and normalization, checked in [arXiv:1502.06827v3](https://arxiv.org/abs/1502.06827v3).
