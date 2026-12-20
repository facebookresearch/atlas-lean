# The intensity and CLE parameter of a nonpercolating loop soup

In the unit disk let $\alpha>0$ be the intensity multiplying the [Brownian loop measure](../brownian-loop-measure-and-loop-soup.md), and put $c=2\alpha$. Assume the [nonpercolating cluster conditions](loop-soup-clustering-dichotomy.md): almost surely the cluster closures are compactly contained in the disk, pairwise disjoint, and infinitely numerous. Let $\Gamma$ be the [outer boundaries of the outermost clusters](loop-soup-clusters-and-outer-boundaries.md).

Then $\Gamma$ has the law of the branching-SLE ensemble $\mathrm{CLE}_\kappa$ with $\kappa\in(8/3,4]$ satisfying

$$
c=\frac{(3\kappa-8)(6-\kappa)}{2\kappa}.
$$

The hypothesis concerns cluster geometry; it does not assume in advance that a specified numerical intensity is nonpercolating. Sheffield and Werner print the intensity measure as $c\mu$; here the multiplier is $\alpha=c/2$, using Lupu's correction, and $c$ is the parameter on the right-hand side of the displayed relation.

## Depends on

- [Brownian loop measure and Brownian loop soup](../brownian-loop-measure-and-loop-soup.md)
- [The loop-soup clustering dichotomy before identifying the threshold](loop-soup-clustering-dichotomy.md)
- [Brownian loop-soup clusters and their outer boundaries](loop-soup-clusters-and-outer-boundaries.md)
- [The rooted branching definition of $\mathrm{CLE}_\kappa$](branching-cle-law.md)

## Proof depends on

- [The outermost cluster boundaries satisfy the simple CLE axioms](subcritical-loop-soup-boundaries.md)
- [The restriction axioms characterize the branching-SLE laws](simple-cle-markovian-characterization.md): identify the family before identifying its parameter.
- [Conformal invariance and restriction property of the Brownian loop measure](../conformal-invariance-and-restriction-of-brownian-loop-measure.md)
- [Lawler–Schramm–Werner classification of chordal conformal restriction measures](../chordal-conformal-restriction-measures.md): the chordal restriction framework, not the full pinned-law weight comparison.

## Expansion

Give the pinned-excursion identification used in the proof of Proposition 10.2 (Theorem 1.2 and §6), not just the ensemble characterization of Theorem 1.4. Isolate the SLE restriction martingale from reference [17] and the corresponding loop-measure weight with the corrected intensity multiplier. On the soup side state the Poisson disjoint-occurrence inequality from reference [3] used to control the error when comparing pinned laws. Neither the fixed-domain restriction of the soup nor the classification of chordal restriction measures by itself proves the parameter formula.

## Sources

- S. Sheffield and W. Werner, *Conformal loop ensembles: the Markovian characterization and the loop-soup construction*, Ann. of Math. 176 (2012), 1827–1917, [doi:10.4007/annals.2012.176.3.8](https://doi.org/10.4007/annals.2012.176.3.8), Corollary 10.1 and Proposition 10.2.
- T. Lupu, *Convergence of the two-dimensional random walk loop-soup clusters to CLE*, J. Eur. Math. Soc. 21 (2019), 1201–1227, [doi:10.4171/JEMS/859](https://doi.org/10.4171/JEMS/859), §1 and equation (1.2), checked in [arXiv:1502.06827v3](https://arxiv.org/abs/1502.06827v3).
