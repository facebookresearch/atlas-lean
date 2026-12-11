# The surviving loop soup after removing exterior clusters

Let $\mathcal L$ be a [Brownian loop soup](../brownian-loop-measure-and-loop-soup.md) in the unit disk $\mathbb D$ at intensity $\alpha>0$. Suppose that the probability that its family of [cluster closures](loop-soup-clusters-and-outer-boundaries.md) equals $\{\overline{\mathbb D}\}$ is strictly less than one. Fix a deterministic open subset $U$ of $\mathbb D$ and remove from $U$ every cluster closure that is not contained in $U$. Write $U^*$ for the remainder.

On $U^*\ne\varnothing$, conditionally on $U^*$, the loops of $\mathcal L$ lying entirely in $U^*$ have the law of a Brownian loop soup in $U^*$ at the same intensity $\alpha$. This is conditioning on the region left after removing *clusters*, not merely dropping individual loops that cross the boundary of the original deterministic subset.

## Depends on

- [Brownian loop measure and Brownian loop soup](../brownian-loop-measure-and-loop-soup.md)
- [Brownian loop-soup clusters and their outer boundaries](loop-soup-clusters-and-outer-boundaries.md)

## Proof depends on

- [Conformal invariance and restriction property of the Brownian loop measure](../conformal-invariance-and-restriction-of-brownian-loop-measure.md): the independence of Poisson restrictions on a deterministic region is applied to dyadic approximations to the random remainder.

## Sources

- S. Sheffield and W. Werner, *Conformal loop ensembles: the Markovian characterization and the loop-soup construction*, Ann. of Math. 176 (2012), 1827–1917, [doi:10.4007/annals.2012.176.3.8](https://doi.org/10.4007/annals.2012.176.3.8), Lemma 9.2 and its proof.
