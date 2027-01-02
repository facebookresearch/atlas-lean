# Border determinant lower bound for smooth forms

Let $\sigma$ be a finite set of $d\ge2$ variables, $r\ge2$, and $f\in\mathbb C[X_v : v\in\sigma]$ homogeneous of degree $r$ such that the only common zero of $f$ and all its first partial derivatives is $0$. If $f$ has a size-$n$ border determinant, in the sense of [border and exact determinants of a given size](border-and-exact-determinants-of-a-given-size.md), then

$$
\frac{(r-1)(d-1)}{4e}\le n.
$$

## Depends on

- [Border and exact determinants of a given size](border-and-exact-determinants-of-a-given-size.md)

## Proof depends on

- [Polar zero counts bound border determinants of smooth forms](smooth-form-polar-zero-count-bound.md)

## Proof outline

With $K=d-2$, the polar count gives $r(r-1)^K\le2^K\binom{2n-1}{K+1}$. Since $b!\ge(b/e)^b$ by Stirling's formula, $\binom ab\le(ea/b)^b$, so $(r-1)^{K+1}\le r(r-1)^K\le2^{K+1}\big(2en/(K+1)\big)^{K+1}$, that is $r-1\le4en/(K+1)$ with $K+1=d-1$.

## Sources

- OpenAI, complete Lean proofs of [`factorial_exp_lower`, `choose_exp_bound` and `smooth_count_numerical_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/Determinantal/BorderPolars.lean#L294-L354) and [`Polar.HasBorderDeterminant.smooth_lower_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/Determinantal/BorderPolars.lean#L391-L416), part of the proof of `smooth_initial_form_lower_bound`, which the repository's [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SmoothInitialForm.json) names as the solution of its [challenge statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SmoothInitialForm.lean#L35-L53), permitting only the axioms `propext`, `Quot.sound` and `Classical.choice`.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
