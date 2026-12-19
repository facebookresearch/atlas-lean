# The common-annihilator lower bound on vertex connectivity

If $R$ is a finite commutative local ring with maximal ideal $\mathfrak m$ and $\mathfrak m^2\ne0$, then

$$\alpha_R\leq \kappa_R\leq \lambda_R\leq \delta_R,$$

where $\alpha_R$ counts the nonzero elements annihilating $\mathfrak m$. The first inequality compares the ring’s annihilator with a graph cut; the other two compare graph parameters.

## Depends on

- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [The annihilator count for a finite local ring](nonzero-annihilator-count.md)
- [Cut sizes and minimum degree for a zero-divisor graph](cut-parameters.md)

## Proof depends on

- [Common annihilators lie in every separating vertex cut](vertices-required-in-a-cut.md)
- [Characterization of $k$-vertex-connectivity by vertex deletion](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/vertex-connectivity/is-vertex-connected-iff.md)
- [Edge cuts separating two vertices](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/menger-s-theorem/is-stedge-cut.md)
- [Minimum degree of a finite graph](../../../../GraphTheory/graph-ramsey-theory/ramsey-graphs-for-the-triangle/has-min-degree.md)
- [Noncompleteness when the maximal ideal has nonzero square](noncomplete-when-maximal-ideal-square-nonzero.md)

## Expansion


The noncompleteness lemma lets vertex-connectivity be computed by a minimum separating vertex cut. The lower bound still depends on showing that every such cut contains all nonzero elements annihilating the maximal ideal. The two upper comparisons use Whitney’s inequalities, recalled as Proposition 2.2.

## Related results

- [Whitney’s connectivity inequalities](https://github.com/facebookresearch/atlas-lean/blob/3ea26bd352418ff5c3a0e21e8207877192d172f2/MathlibExt/Combinatorics/SimpleGraph/WhitneyConnectivity.lean#L72-L81), for the two graph-only comparisons.

## Sources

- R. Akhtar and L. Lee, [*Connectivity of the zero-divisor graph for finite rings*](https://doi.org/10.2140/involve.2016.9.415), *Involve* 9 (2016), 415–422, §3, (1), p. 418, using the graph inequalities recalled as Proposition 2.2, p. 417.
