# General Mahler volume-product bound and simplex equality

Let $n\geq1$ and let $K\subset\mathbb R^n$ be compact and convex with nonempty interior. For $z\in\operatorname{int}K$ put $K_z^\circ=\{y:y\cdot(x-z)\leq1\text{ for every }x\in K\}$ and $M(K)=\inf_z |K|\,|K_z^\circ|$, with Euclidean Lebesgue volume. The center ranges over the interior, without a symmetry assumption.

Mahler's conjecture for general convex bodies asserts that $M(K)\geq(n+1)^{n+1}/(n!)^2$ for every such $K$ and every $n\ge1$; its equality case, as Fradelizi, Meyer and Zvavitch pose it, is that equality holds only when $K$ is a simplex (the convex hull of $n+1$ affinely independent points).

## Remarks

**The source's version.** Iriyeh and Shibata state: "Any $K\in\mathcal{K}^{n}$ satisfies that $\mathcal{P}(K)=\min_{z\in\operatorname{int}K}\lvert K\rvert\,\lvert K^{z}\rvert\geq\frac{(n+1)^{n+1}}{(n!)^{2}}$." (Section 1.1, "Conjecture (Non-symmetric Mahler's conjecture)"), where $\mathcal{K}^{n}$ is "the set of all convex bodies in $\mathbb{R}^{n}$" and "the polar body of $K$ with respect to $z$ is defined by $K^{z}=\left\{y\in\mathbb{R}^{n};(y-z)\cdot(x-z)\leq 1\text{ for any }x\in K\right\}$" (Section 1.1). The source adds: "This was proved by Mahler for $n=2$ (see [Ma1])." and "Note that non-symmetric Mahler's conjecture remains open for $n\geq 3$" (Section 1.1). Kim recalls that "it was conjectured by Mahler in [17, 18] that $\mathcal{P}(K)$ is minimized at the cube $B_{\infty}^{n}$ in the class of symmetric convex bodies in $\mathbb{R}^{n}$, and minimized at the simplex $\Delta^{n}$ in the class of general convex bodies in $\mathbb{R}^{n}$" (Section 1).

Fradelizi, Meyer and Zvavitch pose the equality case with the conjecture. In their paper, after the inequality $\mathcal{P}(K)\geq\mathcal{P}(\Delta_n)=\frac{(n+1)^{n+1}}{(n!)^{2}}$ for every convex body $K$ in $\mathbb{R}^n$, their (1): "It is also conjectured that equality in (1) is attained only if $K$ is a simplex." (Section 1). Their survey states: "For every convex body $K$ in $\mathbb{R}^{n}$, one has $\mathcal{P}(K)\geq\mathcal{P}(\Delta_{n})=\frac{(n+1)^{n+1}}{(n!)^{2}}$, where $\Delta_{n}$ is a simplex in $\mathbb{R}^{n}$, with equality if and only if $K=\Delta_{n}$." (Section 3, Conjecture 1), and records that "The case of equality in dimension $2$ was obtained by Meyer [Me2] for general bodies" (Section 3).

The symmetric case is [the symmetric Mahler conjecture](../symmetric-mahler-volume-bound/symmetric-mahler-sharp-bound.md).

OpenAI's manuscript "The Mahler Conjecture for General Convex Bodies" (September 22, 2026) states: "We resolve the Mahler conjecture for general convex bodies positively. For every convex body $K\subset\mathbb R^n$, $n\ge1$, with Santaló point $s(K)$, $|K|\,|(K-s(K))^\circ|\ge(n+1)^{n+1}/(n!)^2$, with equality exactly for simplices." (abstract). The source is an unrefereed preprint.

## Depends on
- [Polar set](../../../../Analysis/convex-analysis-and-variations/convex-cones-polars-and-convex-topology/polar-sets/polar-set.md), applied to the translated body.

## Proof depends on
Control of the translated polar volume as the center varies, the sharp lower estimate for nonsymmetric bodies, and the rigidity implication at equality.

## Expansion
Separate the interior center minimization, explicit simplex evaluation, sharp inequality and equality rigidity. Keep the Euclidean volume normalization instead of importing the symmetric result or a functional analogue.

## Sources

- H. Iriyeh and M. Shibata, "Symmetric Mahler's conjecture for the volume product in the 3-dimensional case", *Duke Math. J.* 169 (2020), 1077–1134, <https://doi.org/10.1215/00127094-2019-0072>. Locators and quotations are those of arXiv:1706.01749v3, <https://arxiv.org/abs/1706.01749>.
- K. Mahler, "Ein Minimalproblem für konvexe Polygone", *Mathematica (Zutphen) B* 7 (1939), 118–127, for the case $n=2$, as cited by Iriyeh and Shibata ([Ma1]).
- J. Kim, "Minimal volume product near Hanner polytopes", *J. Funct. Anal.* 266 (2014), 2360–2402, <https://doi.org/10.1016/j.jfa.2013.08.008>. Locators and quotations are those of arXiv:1212.2544v1, <https://arxiv.org/abs/1212.2544>.
- M. Fradelizi, M. Meyer and A. Zvavitch, "An application of shadow systems to Mahler's conjecture", *Discrete Comput. Geom.* 48 (2012), 721–734, <https://doi.org/10.1007/s00454-012-9435-3>. Quotation from the published version.
- M. Fradelizi, M. Meyer and A. Zvavitch, "Volume product", in *Harmonic Analysis and Convexity*, De Gruyter, 2023, 163–222, <https://doi.org/10.1515/9783110775389-005>. Locators and quotations are those of arXiv:2301.06131v1, <https://arxiv.org/abs/2301.06131>.
- OpenAI, "The Mahler Conjecture for General Convex Bodies", manuscript dated September 22, 2026, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Mahler-Conjecture-for-General-Convex-Bodies-September-22-2026/paper.pdf> (unrefereed).
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
