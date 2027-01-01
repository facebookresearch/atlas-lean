# The lowest homogeneous component keeps a border determinant

Let $\sigma$ be a finite set of variables, $n$ and $r$ natural numbers, and $q\in\mathbb C[X_v : v\in\sigma]$ a polynomial with a size-$n$ border determinant, in the sense of [border and exact determinants of a given size](border-and-exact-determinants-of-a-given-size.md), whose homogeneous components of every degree less than $r$ vanish. Then the homogeneous component of degree $r$ of $q$ has a size-$n$ border determinant.

## Depends on

- [Border and exact determinants of a given size](border-and-exact-determinants-of-a-given-size.md)

## Proof depends on

- [Border determinants under substitution, scaling and limits](border-determinants-under-substitution-scaling-and-limits.md)

## Proof outline

For $t\ne0$, the polynomial $t^{-r}q(tX)$ is a scalar multiple of an affine substitution of $q$, so it has a size-$n$ border determinant. The coefficient of a monomial of degree $k$ in it is $t^{k-r}$ times its coefficient in $q$, which is zero for $k<r$. Along $t=2^{-j}$ these coefficients therefore converge to the coefficients of the degree-$r$ component, and the limit has a size-$n$ border determinant.

## Sources

- OpenAI, complete Lean proofs of [the coefficients of normalized dilations and their limit](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/Determinantal/InitialForm.lean#L13-L102) and [`HasBorderDeterminant.lowest_homogeneousComponent`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/Determinantal/InitialForm.lean#L104-L123), part of the proof of `smooth_initial_form_lower_bound`, which the repository's [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SmoothInitialForm.json) names as the solution of its [challenge statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SmoothInitialForm.lean#L35-L53), permitting only the axioms `propext`, `Quot.sound` and `Classical.choice`.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
