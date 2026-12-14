# Hyperbolic ruled families of differential norm below one have finite parallelogram covers at scale √2

With the vertical scale $\sqrt2$ and unit segment length, a field whose differential has trace zero, negative determinant and norm uniformly smaller than one gives a ruled family covered by finitely many parallelogram cylinders at its projection cost plus any positive error.

**Theorem.** Let $D \subseteq \mathbb{R}^2$ be compact with boundary of measure zero, let the field $v$ be [$C^1$ near $D$](ruled-families-and-cylinder-covers.md), and let $\kappa < 1$ be such that at every $p \in D$ the differential has trace zero, negative determinant and $\lVert Dv(p) \rVert \le \kappa$, the [operator norm](ruled-families-and-cylinder-covers.md) of $Dv(p)$ as a linear map of the Euclidean plane. Write $H = \sqrt2$. Then for every $\varepsilon > 0$ the [physical ruled family](ruled-families-and-cylinder-covers.md) $S_H(D, v, 1)$ has a finite cover by parallelogram cylinders of cost at most

$$H\int_D \left(1 + v_1(p)^2 + 2\,v_2(p)^2\right)^{-1/2} dp + \varepsilon,$$

which is $H\int_D w_H(v(p))\,dp + \varepsilon$ since $H^2 = 2$. The bound $\kappa$ is not asked to be nonnegative; for a negative $\kappa$ the hypothesis holds only when $D$ is empty.

## Depends on

- [Cylinders, covers and ruled families](ruled-families-and-cylinder-covers.md)

## Proof depends on

- [Physical hyperbolic ruled families have finite parallelogram covers at their projection cost](physical-hyperbolic-ruled-approximation.md)

## Sources

- OpenAI Math, the Comparator challenge [`RuledCovering.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RuledCovering.lean) at commit `3344da59991ed94f9ba711217b29c1d760badfa6`: the clause `OrthogonalGridStatement` of `OAI.RuledApproximation.fullMain`, which this page states. The repository proves that theorem in [`Main.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/RuledCovering/Main.lean) at the same commit, this clause by `orthogonalGrid` in [`SpecializedCover.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/RuledCovering/SpecializedCover.lean), which derives hyperbolicity at length $1$ from the trace, determinant and norm conditions; its Comparator configuration [`RuledCovering.json`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RuledCovering.json) names `OAI.RuledApproximation.fullMain` as the solution of the challenge and permits only the axioms `propext`, `Quot.sound` and `Classical.choice`. The solution's Lean sources, `Main.lean` and the modules under `lean/OAI/Geometry/RuledCovering` that it imports, carry no `sorry`; the `sorry` in the challenge file is its statement placeholder (read 12 December 2026).
