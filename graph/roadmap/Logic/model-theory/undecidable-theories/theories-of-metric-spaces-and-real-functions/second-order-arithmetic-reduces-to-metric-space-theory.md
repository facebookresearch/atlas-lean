# Second-order arithmetic reduces to the theory of metric spaces

The language $\mathcal L_M$ has a scalar sort interpreted as the ordered field $(\mathbb R,+,\cdot,<,0,1)$, a point sort, and a distance function from pairs of points to scalars. A metric takes nonnegative real values, is zero exactly on equal points, is symmetric, and satisfies the triangle inequality. Let $\mathrm{MS}$ be the set of $\mathcal L_M$-sentences true in every real metric space.

There is a primitive recursive reduction of $\mathrm{TA}^2$ to $\mathrm{MS}$.

Here $\mathrm{TA}^2$ is the set of sentences true in standard second-order arithmetic: number variables range over $\mathbb N=\{0,1,2,\ldots\}$ and set variables range over its full power set. A primitive recursive reduction is a primitive recursive map on sentence codes for which membership in the source set is equivalent to membership of the image in the target set.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Metric on a set, as a function](../../../../ComputerScience/machine-learning/unsupervised-learning/single-linkage-hierarchical-clustering/is-metric-fn.md)

## Proof depends on

- [Definability of natural numbers over the real field gives a reduction of second-order arithmetic](definability-of-naturals-over-the-real-field.md)

## Remarks

The source's claims beyond the statement above. “The theory of metric spaces, is therefore not arithmetical, i.e., it is not definable by any formula of first-order arithmetic, and hence it is not recursively enumerable and it is not recursively axiomatizable.” (Source, paragraph immediately following the proof of Theorem 4.)

## Sources

- R. M. Solovay, R. D. Arthan and J. Harrison, "Some new results on decidability for elementary algebra and geometry", *Annals of Pure and Applied Logic* 163(12) (2012), 1765–1802, doi:[10.1016/j.apal.2012.04.003](https://doi.org/10.1016/j.apal.2012.04.003); [arXiv:0904.3482v3](https://arxiv.org/abs/0904.3482v3), whose numbering is used: Theorem 4 and its proof, in the metric-space part of the section containing Theorems 4–5; the following paragraph supplies the quoted consequence.
