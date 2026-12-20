# Admissible lattice approximations of a planar domain

An admissible domain is a bounded open planar set whose boundary has finitely many connected components, each of positive diameter. Admissible lattice approximations of it are subsets $D_N$ of $\mathbb{Z}^2$ that, scaled by $1/N$, stay at $\ell^\infty$-distance more than $1/N$ from the complement and eventually contain every point at a fixed positive distance from it.

Identify $\mathbb{C}$ with $\mathbb{R}^2$, and let $\operatorname{dist}_\infty(u,S)=\inf_{v\in S}\max\{|u_1-v_1|,|u_2-v_2|\}$ for a nonempty set $S\subseteq\mathbb R^2$. Let $\mathfrak{D}$ be the class of sets $D \subset \mathbb{C}$ that are bounded and open and whose topological boundary $\partial D$ is the union of finitely many connected components, each of positive Euclidean diameter. Its members are the **admissible domains**. A family $(D_N)_{N \ge 1}$ of subsets of $\mathbb{Z}^2$ is a **sequence of admissible lattice approximations** of $D \in \mathfrak{D}$ if, for every $N \ge 1$,

$$
D_N \subseteq \{x \in \mathbb{Z}^2 : \operatorname{dist}_\infty(x/N, D^c) > 1/N\},
$$

and if, for each $\delta > 0$,

$$
D_N \supseteq \{x \in \mathbb{Z}^2 : \operatorname{dist}_\infty(x/N, D^c) > \delta\}
$$

for all $N$ large enough, depending on $\delta$.

## Depends on

- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Connected components of a planar set](../../../Analysis/complex-analysis/zeros-of-polynomials/lemniscates-of-polynomials/convexity-of-lemniscate-components-erdos-problem/components-in.md)
- [Diameter of a set](../../../Analysis/fixed-point-theory/browder-g-hde-kirk-fixed-point-theorem/metric-diameter.md)
- [Distance to a subset of a metric space](../../../Topology/metric-spaces/distance-to-a-set.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. "Note that this still ensures that $x \in D_N$ implies $x/N \in D$." (p. 13). On why the definition is not simply $\{x \in \mathbb{Z}^2 : x/N \in D\}$: "a natural choice would be to work with plain discretizations $\{x \in \mathbb{Z}^2 : x/N \in D\}$. However, this is too crude because parts of $\partial D$ could be missed out completely" (p. 13).

## Sources

- M. Biskup, *Extrema of the two-dimensional discrete Gaussian free field*, in M. T. Barlow and G. Slade (eds.), *Random Graphs, Phase Transitions, and the Gaussian Free Field*, Springer Proc. Math. Stat. 304 (2020), 163–407, [DOI](https://doi.org/10.1007/978-3-030-32011-9_3); numbering and pages as in [arXiv:1712.09972v4](https://arxiv.org/abs/1712.09972v4): Definition 1.14, p. 12, and Definition 1.16, p. 13.
