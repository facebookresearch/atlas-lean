# A single-lattice covering bound of order n log n

There is an absolute real constant $C>0$ such that, for every integer $n\ge2$ and every convex body $K\subset\mathbb R^n$, some discrete full-rank additive lattice $L\le\mathbb R^n$ satisfies

$$K+L=\mathbb R^n,\qquad |K|/\operatorname{covol}(L)\le Cn\log n.$$

Every point must be covered, not merely almost every point. The numerator $|K|$ is the Lebesgue measure of $K$ and the denominator is the [covolume](covolume-of-a-lattice.md) of the [lattice](full-rank-lattice.md) $L$, both in real coordinates, without symmetry or volume normalization; $\log$ is the natural logarithm, and another base changes only the constant $C$. The condition $K+L=\mathbb R^n$ is the [covering of space by translates of $K$ along $L$](lattice-covers-a-convex-body.md).

As of 12 December 2026, for a single lattice and an arbitrary convex body, the refereed bound this page cites is $cn^2$: Ordentlich, Regev and Weiss prove that the infimum of $|K|/\operatorname{covol}(L)$ over full-rank lattices $L$ with $K+L=\mathbb R^n$ is at most $cn^2$, for an absolute constant $c$ (Theorem 1.1, which normalizes $L$ to covolume one and covers by a dilate of $K$; the dilate's volume is this quotient). The bound $Cn\log n$ is claimed in an OpenAI preprint, *A single-lattice covering bound of order n log n* (September 23, 2026), Theorem 1.1, which is unrefereed. The openai/math repository at commit 3344da59 states it in Lean as `OAI.SingleLatticeCovering.single_lattice_covering`, with a Comparator configuration whose permitted axioms are `propext`, `Quot.sound` and `Classical.choice`, and its formalization catalogue records the review status `unchecked`. A preprint of Li and Liu (arXiv:2607.28429, version 1 of 30 July 2026, unrefereed) states in its abstract the bound $Cn\log n\,(\log\log n)^{10/3+o(1)}$.

## Depends on

- [Convex body](../hadwiger-covering-and-illumination-problem/is-convex-body.md)
- [Full-rank lattice](full-rank-lattice.md)
- [Covolume of a lattice](covolume-of-a-lattice.md)
- [Covering $\mathbb R^n$ by translates of a set along a lattice](lattice-covers-a-convex-body.md)

## Proof depends on

- One-lattice construction with uniform dimension-dependent density bound (not a union of covering translates of several lattices).

## Expansion

The definitions of a lattice, its covolume and an exact covering along a lattice are separate pages. The one-lattice construction and the exact covering argument have no page: the only source this page cites for them is the unrefereed preprint below.

## Sources

- OpenAI Math, [`single_lattice_covering`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SingleLatticeCovering.lean#L20-L25) (statement and local definitions), with its [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SingleLatticeCovering.json) and the [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml).
- OpenAI, *A single-lattice covering bound of order n log n* (September 23, 2026), Theorem 1.1, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-single-lattice-covering-bound-of-order-n-log-n-September-23-2026/paper.pdf). The source is an unrefereed preprint.
- O. Ordentlich, O. Regev and B. Weiss, *New bounds on the density of lattice coverings*, J. Amer. Math. Soc. 35 (2022), 295–308, [doi:10.1090/JAMS/984](https://doi.org/10.1090/JAMS/984), Theorem 1.1.
- H. Li and X. Liu, *Nearly linear lattice coverings of arbitrary convex bodies*, [arXiv:2607.28429v1](https://arxiv.org/abs/2607.28429v1) (30 July 2026), abstract. The source is an unrefereed preprint.
