# Sharp filling of compactly supported integral cycles in proper CAT(0) spaces, as a statement

Write $\omega_{n+1}$ for the Euclidean volume of the open unit ball in $\mathbb R^{n+1}$ and put $a_n=(n+1)\omega_{n+1}$ and $c_n=1/((n+1)a_n^{1/n})$. The source uses integral metric currents in the finite-mass sense, with integer rectifiability for both $T$ and $\partial T$: disjoint images of bounded Borel bi-Lipschitz coordinate pieces, integrable integer multiplicities, and summable masses. Mass is the infimum of the total masses of finite measures bounding the current on a bounded Lipschitz coefficient and unit-Lipschitz coordinate functions.

Let $X$ be a proper metric space with its Borel measurable structure. Require chosen constant-speed segments between any two points, with squared-distance Euclidean comparison for pairs of points on segments issuing from a common origin. This is the statement that, for every integer $n\ge2$ and every compactly supported integral $n$-current $T$ with $\partial T=0$, there is a compactly supported integral $(n+1)$-current $S$ with $\partial S=T$ and $\mathbf M(S)\le c_n\mathbf M(T)^{(n+1)/n}$. In particular the zero cycle is allowed.

Kleiner (1992) stated as Conjecture 1 that every compact domain with smooth boundary in a complete, simply connected Riemannian manifold of nonpositive sectional curvature satisfies the Euclidean isoperimetric inequality. He recorded that its two- and four-dimensional cases had been proved by Weil and by Croke, and proved the three-dimensional case. A proof of the statement here has been claimed in an OpenAI preprint, "Sharp integral fillings in CAT(0) spaces" (23 September 2026); a later preprint by Lytchak, "Euclidean filling inequalities in CAT(0) spaces" (9 November 2026), describes itself as clarifying and streamlining that proof.

## Depends on

- [CAT(0) four-point comparison](../../../Geometry/metric-geometry/nonpositive-curvature/cat-0-spaces/is-cat0-four-point.md)

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.CAT0Fillings.sharp_integral_filling` in the challenge file [lean/ComparatorChallenges/SharpCAT0Filling.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SharpCAT0Filling.lean), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SharpCAT0Filling.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/337.md)
- B. Kleiner, *An isoperimetric comparison theorem*, Inventiones Mathematicae 108 (1992), 37–47, <https://doi.org/10.1007/BF02100598>: Conjecture 1 and the paragraph after it; read in a copy of the published article posted for a course, <https://math.jhu.edu/~js/Math748/kleiner.iso.pdf>.
- OpenAI, *Sharp integral fillings in CAT(0) spaces* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Sharp-integral-fillings-in-CAT%280%29-spaces-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- A. Lytchak, *Euclidean filling inequalities in CAT(0) spaces*, [arXiv:2611.13159v1](https://arxiv.org/abs/2611.13159v1) (9 November 2026): abstract. The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
