# A whole-space Sobolev representative on coordinate lines

Suppose $u\in W^{1,p}(\mathbb R^n)$ with $1\le p\le\infty$. There is a single representative $v$ equal to $u$ Lebesgue-almost everywhere in $\mathbb R^n$ such that, for every coordinate direction $e_i$:

- For almost every $z$ in the perpendicular coordinate hyperplane (with its $(n-1)$-dimensional Lebesgue measure), $t\mapsto v(z+t e_i)$ is absolutely continuous on each compact interval of the real line.
- The classical partial derivative of $v$ in direction $e_i$ exists and agrees with the $i$th weak derivative of $u$ almost everywhere in $\mathbb R^n$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak partial derivative on an open set](../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [Absolutely continuous function on an interval](../absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Nikodym’s characterization by absolute continuity on coordinate lines](nikodym-characterization-on-coordinate-lines.md): on each open cube in a countable exhaustion.
- [Almost-everywhere properties pass to almost every section](../../../integration/product-measures-and-iterated-integrals/iterated-integrals/almost-everywhere-properties-pass-to-almost-every-section.md): for equality of local representatives at almost every parameter on almost every line in an overlap.
- [Absolute continuity implies continuity on the interval](../absolute-continuity-on-an-interval/absolute-continuity-implies-continuity.md): on each compact subinterval of a good line section.
- [Continuous functions agree on open sets from almost-everywhere equality](../../../measures/measures-and-countable-additivity/measures/continuous-functions-agree-on-open-sets-from-almost-everywhere-equality.md): on the open parameter interval in the smaller cube.
- [Countable subadditivity of a measure](../../../measures/measures-and-countable-additivity/measures/measure-i-union-le.md): for the countably many exceptional sets in each direction.
- [Outer measure of a Cartesian rectangle](../../../integration/product-measures-and-iterated-integrals/iterated-integrals/rectangle-product-measure.md): the lines over a null set of base points form a null set.

## Expansion

- Supply the passage from Theorem 2.36 on relatively compact open sets to the single representative in Remark 2.37(1). For the increasing cubes $(-m,m)^n$, compare the local representatives on every pairwise overlap and in each coordinate direction. Distinguish ambient null sets from exceptional sets of base points. Obtain agreement at every parameter in the open overlap on good lines, not just almost everywhere on them.
- Specify one pointwise choice on the exhaustion, independent of direction. Verify that on each good line it agrees throughout every compact interval with one local representative and that the classical partial derivatives agree almost everywhere with the given weak derivatives. Include $n=1$, where the base hyperplane consists of a single point with mass one.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026 (PDF of 20 September 2026), §2.6, [Remark 2.37(1), p. 55](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=58). The [forward proof of Theorem 2.36, pp. 56–58](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=59) treats the localized function with compact support; the exhaustion step is left to expand here.
- Mathlib, [`EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.lean#L123-L130), [`MeasureTheory.volume_preserving_piFinSuccAbove`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/Pi.lean#L821-L824) and [`MeasureTheory.Measure.measurePreserving_swap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L724-L725) for the coordinate product measure, with the base point first.
