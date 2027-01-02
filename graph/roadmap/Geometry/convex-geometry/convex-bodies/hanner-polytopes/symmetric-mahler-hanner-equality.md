# Hanner equality characterization for the symmetric Mahler product

For $n\geq1$ and a compact convex origin-symmetric $K\subseteq\mathbb R^n$ with nonempty interior, write $K^\circ=\{y:y\cdot x\leq1\text{ for every }x\in K\}$ and $|K|$, $|K^\circ|$ for their volumes. Call $K$ a *Hanner body* if it is the image by an invertible real linear map of a body recursively built as follows: start with intervals $[-a,a]$ with $a>0$, and take products $A\times B$ or convex hulls of $(A\times\{0\})\cup(\{0\}\times B)$ in the combined coordinates.

The statement that $|K|\,|K^\circ|=4^n/n!$ only when $K$ is a Hanner body is the equality half of the symmetric Mahler conjecture as Fradelizi, Meyer and Zvavitch pose it (their Conjecture 2).

Every Hanner body has $|K|\,|K^\circ|=4^n/n!$, the value conjectured to be the least possible volume product ([the symmetric Mahler conjecture](../symmetric-mahler-volume-bound/symmetric-mahler-sharp-bound.md)).

## Remarks

Fradelizi, Meyer and Zvavitch pose the conjecture with its equality case: "For every centrally symmetric convex body $K$ in dimension $n$, one has $\mathcal{P}(K)\geq\mathcal{P}(B_{\infty}^{n})=\frac{4^{n}}{n!}$, where $B_{\infty}^{n}=[-1,1]^{n}$ is a cube, with equality if and only if $K$ is a Hanner polytope (see Definition 4 below)." (Section 3, Conjecture 2), where "In dimension $1$, Hanner polytopes are symmetric segments. Suppose that Hanner polytopes are defined in all dimension $m\leq n-1$. A Hanner polytope in dimension $n$ is the unit ball of an $n$-dimensional normed space $H$ such that for some $k$-dimensional subspace $E$, $1\leq k\leq n$, and $(n-k)$-dimensional subspace $F$ of $H$, whose unit balls are Hanner polytopes, $1\leq k\leq n-1$, $H$ is the $\ell_{\infty}$-sum or the $\ell_{1}$-sum of $E$ and $F$." (Section 3.1, Definition 4).

Kim recalls that "A symmetric convex body $H$ is called a Hanner polytope if $H$ is one-dimensional, or it is the $\ell_{1}$ or $\ell_{\infty}$ sum of two (lower dimensional) Hanner polytopes", that "the volume product of the cube in $\mathbb{R}^{n}$ is the same as that of all Hanner polytopes in $\mathbb{R}^{n}$", so that "every Hanner polytope is also a candidate for a minimizer of the volume product among symmetric convex bodies" (Section 1), and proves "that every Hanner polytope is a strict local minimizer for the volume product in the class of symmetric convex bodies endowed with the Banach-Mazur distance" (abstract).

Iriyeh and Shibata recall: "Let $K\in\mathcal{K}_{0}^{2}$. Then $\mathcal{P}(K)\geq 8$ with equality if and only if $K$ is a parallelogram." (Theorem 2.1, citing Mahler and Reisner), and prove: "For any three dimensional centrally symmetric convex body $K\in\mathcal{K}_{0}^{3}$, we have $\lvert K\rvert\,\lvert K^{\circ}\rvert\geq\frac{32}{3}$, with equality if and only if either $K$ or $K^{\circ}$ is a parallelepiped." (Theorem 1.1). Here $\mathcal{K}^{n}_{0}$ is "the set of all $K\in\mathcal{K}^{n}$ which are centrally symmetric" (Section 1.1).

OpenAI's manuscript "The symmetric Mahler conjecture and its equality cases" (September 22, 2026) states: "We resolve the symmetric Mahler conjecture positively, including its equality classification. Every origin-symmetric convex body in $\mathbb R^n$ has volume product at least $4^n/n!$, with equality exactly for invertible linear images of Hanner polytopes." (abstract). The source is an unrefereed preprint.

## Depends on
- [Hanner polytope](is-hanner-polytope.md), whose unit-segment and linear-equivalence closure must be compared to the source's interval and outer-linear-image convention.
- [Polar set](../../../../Analysis/convex-analysis-and-variations/convex-cones-polars-and-convex-topology/polar-sets/polar-set.md).

## Proof depends on

- [Sharp symmetric Mahler bound](../symmetric-mahler-volume-bound/symmetric-mahler-sharp-bound.md).

The equality-case passage to metric medians in the gauge space of the body and its dual, and the recursive linear Hanner classification from these properties.

## Expansion

Prove the metric-median implication at equality and the resulting decomposition, with induction on dimension. Separately evaluate Hanner volume products using polarity interchanging products and joins, and verify the equivalence of the interval convention with the usual unit-segment convention up to invertible linear maps.

## Sources

- J. Kim, "Minimal volume product near Hanner polytopes", *J. Funct. Anal.* 266 (2014), 2360–2402, <https://doi.org/10.1016/j.jfa.2013.08.008>. Locators and quotations are those of arXiv:1212.2544v1, <https://arxiv.org/abs/1212.2544>.
- H. Iriyeh and M. Shibata, "Symmetric Mahler's conjecture for the volume product in the 3-dimensional case", *Duke Math. J.* 169 (2020), 1077–1134, <https://doi.org/10.1215/00127094-2019-0072>. Locators and quotations are those of arXiv:1706.01749v3, <https://arxiv.org/abs/1706.01749>.
- M. Fradelizi, M. Meyer and A. Zvavitch, "Volume product", in *Harmonic Analysis and Convexity*, De Gruyter, 2023, 163–222, <https://doi.org/10.1515/9783110775389-005>. Locators and quotations are those of arXiv:2301.06131v1, <https://arxiv.org/abs/2301.06131>.
- OpenAI, "The symmetric Mahler conjecture and its equality cases", manuscript dated September 22, 2026, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-symmetric-Mahler-conjecture-and-its-equality-cases-September-22-2026/paper.pdf> (unrefereed).
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
