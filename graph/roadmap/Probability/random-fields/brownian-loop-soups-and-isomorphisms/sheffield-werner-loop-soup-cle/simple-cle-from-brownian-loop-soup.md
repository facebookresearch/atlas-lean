# The outermost Brownian loop-soup boundaries have the simple CLE law

Let $D$ be a proper simply connected planar domain. For $0<\alpha\le1/2$, sample a [Brownian loop soup](../brownian-loop-measure-and-loop-soup.md) in $D$ with intensity measure $\alpha\mu_D^{\mathrm{loop}}$. Take the [outer boundaries of the outermost clusters](loop-soup-clusters-and-outer-boundaries.md), with the filling formed from the closure of each cluster's union of traces. The resulting loop ensemble is nonnested and simple, and has law $\mathrm{CLE}_\kappa$, with the unique $\kappa\in(8/3,4]$ such that

$$
2\alpha=c=\frac{(3\kappa-8)(6-\kappa)}{2\kappa}.
$$

The critical value $\alpha=1/2$ gives $\mathrm{CLE}_4$. Conversely, every law satisfying the [nontrivial simple CLE axioms](../conformal-loop-ensemble-definition.md) in the disk, extended to other proper simply connected domains by conformal transport, is obtained this way at exactly one intensity $\alpha\in(0,1/2]$. The identification is of a collection of loops in law. Sheffield and Werner write the soup intensity measure as $c\mu$; this page uses Lupu's correction $\alpha=c/2$ for the multiplier of the Lawler–Werner measure.

## Depends on

- [Brownian loop measure and Brownian loop soup](../brownian-loop-measure-and-loop-soup.md)
- [Brownian loop-soup clusters and their outer boundaries](loop-soup-clusters-and-outer-boundaries.md)
- [Simple conformal loop ensemble](../conformal-loop-ensemble-definition.md)
- [The rooted branching definition of $\mathrm{CLE}_\kappa$](branching-cle-law.md)

## Proof depends on

- [The exact Brownian loop-soup clustering transition](loop-soup-critical-intensity.md): the nonpercolating cluster conditions hold up to and including the critical intensity.
- [The outermost cluster boundaries satisfy the simple CLE axioms](subcritical-loop-soup-boundaries.md)
- [The intensity and CLE parameter of a nonpercolating loop soup](loop-soup-cle-parameter-relation.md)
- [The restriction axioms characterize the branching-SLE laws](simple-cle-markovian-characterization.md)
- [Conformal invariance and restriction property of the Brownian loop measure](../conformal-invariance-and-restriction-of-brownian-loop-measure.md)

## Sources

- S. Sheffield and W. Werner, *Conformal loop ensembles: the Markovian characterization and the loop-soup construction*, Ann. of Math. 176 (2012), 1827–1917, [doi:10.4007/annals.2012.176.3.8](https://doi.org/10.4007/annals.2012.176.3.8), Theorems 1.4–1.6 and §1.4, including the equivalence of the loop-soup, branching-SLE and restriction descriptions.
- T. Lupu, *Convergence of the two-dimensional random walk loop-soup clusters to CLE*, J. Eur. Math. Soc. 21 (2019), 1201–1227, [doi:10.4171/JEMS/859](https://doi.org/10.4171/JEMS/859), §1 and (1.2) for the normalization of $\alpha$, checked in [arXiv:1502.06827v3](https://arxiv.org/abs/1502.06827v3).
