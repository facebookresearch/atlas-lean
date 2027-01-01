# The loop-soup clustering dichotomy before identifying the threshold

Let $\mathbb D$ be the unit disk. For $c>0$ use a [Brownian loop soup](../brownian-loop-measure-and-loop-soup.md) there with intensity measure $(c/2)\mu_{\mathbb D}^{\mathrm{loop}}$. The parameter $c$ is central charge; $\alpha=c/2$ multiplies the loop measure. Form the [closures of the trace clusters](loop-soup-clusters-and-outer-boundaries.md).

There is a constant $c_0\in(0,\infty)$ with the following properties almost surely:

- If $c>c_0$, there is one cluster and its closure is $\overline{\mathbb D}$.
- If $0<c<c_0$, there are infinitely many clusters, every cluster closure is disjoint from $\partial\mathbb D$, and distinct cluster closures are pairwise disjoint.

Call the three properties in the second case *the nonpercolating cluster conditions*. The threshold $c_0$ is the supremum of positive $c$ for which these conditions hold almost surely. The dichotomy with strict inequalities alone makes no assertion at $c=c_0$.

## Depends on

- [Brownian loop measure and Brownian loop soup](../brownian-loop-measure-and-loop-soup.md)
- [Brownian loop-soup clusters and their outer boundaries](loop-soup-clusters-and-outer-boundaries.md)

## Proof depends on

- [Conformal invariance and restriction property of the Brownian loop measure](../conformal-invariance-and-restriction-of-brownian-loop-measure.md)
- [The surviving loop soup after removing exterior clusters](loop-soup-restriction-after-cluster-removal.md)

## Expansion

Spell out the two comparisons in the proof of Lemma 9.5. For small intensity, introduce the dyadic fractal percolation used to obtain a crossing that avoids the soup and state the relevant Chayes–Chayes–Durrett result (reference [6]). For large intensity, isolate the loop-soup crossing argument that makes the unique cluster dense. The conditional resampling result alone does not establish that the threshold is positive and finite.

## Sources

- S. Sheffield and W. Werner, *Conformal loop ensembles: the Markovian characterization and the loop-soup construction*, Ann. of Math. 176 (2012), 1827–1917, [doi:10.4007/annals.2012.176.3.8](https://doi.org/10.4007/annals.2012.176.3.8), Lemmas 9.3–9.5. The paper writes its soup as $c\mu$; this page names the threshold in the corrected coordinate $c=2\alpha$ from the next source.
- T. Lupu, *Convergence of the two-dimensional random walk loop-soup clusters to CLE*, J. Eur. Math. Soc. 21 (2019), 1201–1227, [doi:10.4171/JEMS/859](https://doi.org/10.4171/JEMS/859), §1, normalization discussion after (1.1), checked in [arXiv:1502.06827v3](https://arxiv.org/abs/1502.06827v3).
