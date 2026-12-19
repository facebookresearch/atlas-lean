# The outermost cluster boundaries satisfy the simple CLE axioms

Use the [Brownian loop soup](../brownian-loop-measure-and-loop-soup.md) in the unit disk with intensity measure $(c/2)\mu_{\mathbb D}^{\mathrm{loop}}$. Suppose its cluster closures almost surely satisfy the [nonpercolating cluster conditions](loop-soup-clustering-dichotomy.md): there are infinitely many, they avoid the boundary, and they are pairwise disjoint. Take the [outer boundaries of the outermost clusters](loop-soup-clusters-and-outer-boundaries.md).

The resulting collection almost surely consists of pairwise disjoint, nonnested Jordan curves in the disk. It is locally finite in the sense that for each positive diameter cutoff only finitely many loops exceed it. The ensemble is nontrivial. With the laws in other proper simply connected domains obtained by conformal transport, it satisfies the conformal restriction axioms of a [simple conformal loop ensemble](../conformal-loop-ensemble-definition.md). The Euclidean diameter assertion here is in the disk.

## Depends on

- [Brownian loop measure and Brownian loop soup](../brownian-loop-measure-and-loop-soup.md)
- [Brownian loop-soup clusters and their outer boundaries](loop-soup-clusters-and-outer-boundaries.md)
- [The loop-soup clustering dichotomy before identifying the threshold](loop-soup-clustering-dichotomy.md)
- [Simple conformal loop ensemble](../conformal-loop-ensemble-definition.md)

## Proof depends on

- [Conformal invariance and restriction property of the Brownian loop measure](../conformal-invariance-and-restriction-of-brownian-loop-measure.md)
- [The surviving loop soup after removing exterior clusters](loop-soup-restriction-after-cluster-removal.md)

## Expansion

Separate the annulus-crossing bound used for local finiteness (Lemma 9.6, including the BK inequality for Poisson processes, reference [3]) from the topology in Lemma 9.7. The latter uses absence of cut points and the fact that the outer boundary of a continuous loop is a continuous loop (the Burdzy–Lawler result cited as [4]); these inputs are not consequences of the disjointness of the cluster closures alone. Then pass from the conditional soup law to the restriction of the ensemble, including the removal of the fillings of the intersecting outermost boundaries.

## Sources

- S. Sheffield and W. Werner, *Conformal loop ensembles: the Markovian characterization and the loop-soup construction*, Ann. of Math. 176 (2012), 1827–1917, [doi:10.4007/annals.2012.176.3.8](https://doi.org/10.4007/annals.2012.176.3.8), Proposition 9.1, Lemmas 9.2, 9.6–9.7, and the end of §9. These geometric and resampling arguments apply when the nonpercolating conditions hold; the numerical threshold is not needed here.
