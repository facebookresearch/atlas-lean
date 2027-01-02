# Polar zero counts bound border determinants of smooth forms

Let $K\ge0$ and $r\ge2$ be integers, $\sigma$ a set of $K+2$ variables, and $f\in\mathbb C[X_v : v\in\sigma]$ homogeneous of degree $r$ such that the only common zero of $f$ and all its first partial derivatives is $0$. If $f$ has a size-$n$ border determinant, in the sense of [border and exact determinants of a given size](border-and-exact-determinants-of-a-given-size.md), then

$$
r\,(r-1)^K\le 2^K\binom{2n-1}{K+1}.
$$

## Depends on

- [Border and exact determinants of a given size](border-and-exact-determinants-of-a-given-size.md)

## Proof depends on

- [Border determinants under substitution, scaling and limits](border-determinants-under-substitution-scaling-and-limits.md)

## Expansion

The bound compares two counts of simple zeros of the same kind of polynomial system, the hypersurface $f=0$ cut by $K$ polars $\sum_jw_{i,j}\,\partial_jf=0$ in an affine chart of projective space. A complete expansion adds pages for:

- the smooth polar certificate: for a smooth form of degree $r$ there are directions $w_1,\ldots,w_K$ and an affine chart in which this system has exactly $r(r-1)^K$ distinct simple zeros, a Bézout count made exact by smoothness;
- the stability of simple zeros: if polynomials of bounded degree converge coefficient by coefficient, each simple zero of a square system built from the limit by fixed linear operators is approached by simple zeros of the systems built from the approximants, distinct zeros by distinct ones; applied to the approximating determinants, for large $j$ the system of $\det(A_0^{(j)}+\sum_vA_v^{(j)}X_v)$ has at least $r(r-1)^K$ distinct simple zeros;
- the determinantal count: for the determinant of an $(m+1)\times(m+1)$ affine pencil, the same system has at most $2^K\binom{2m+1}{K+1}$ distinct simple zeros, by lifting each simple zero to a kernel vector of the pencil in a chart and counting the simple solutions of the lifted system.

The statement does not use a rank condition at a singular point of the variety: the approximation enters only through the stability of simple zeros.

## Sources

- OpenAI, complete Lean proof of [`HasBorderDeterminant.polar_count`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/Determinantal/BorderPolars.lean#L245-L290), stated for variables indexed by `Option (Option τ)` with `τ` of size $K$ and transferred to any set of $K+2$ variables by [`HasBorderDeterminant.rename` and `smooth_rename`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/Determinantal/BorderPolars.lean#L362-L389), with its parts [`smooth_polar_count`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/Determinantal/RankTransfer.lean#L323-L336) and [`smooth_polar_affine_certificate`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/Determinantal/Model.lean#L59-L111), [`coefficient_limit_simple_zeros`, `HasBorderDeterminant.exists_simple_approximant`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/Determinantal/BorderPolars.lean#L50-L108) and [`HasBorderDeterminant.simple_polar_approximant`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/Determinantal/BorderPolars.lean#L160-L180), and [`affine_polar_count`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/Determinantal/BilinearCounts.lean#L333-L385); part of the proof of `smooth_initial_form_lower_bound`, which the repository's [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SmoothInitialForm.json) names as the solution of its [challenge statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SmoothInitialForm.lean#L35-L53), permitting only the axioms `propext`, `Quot.sound` and `Classical.choice`.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
