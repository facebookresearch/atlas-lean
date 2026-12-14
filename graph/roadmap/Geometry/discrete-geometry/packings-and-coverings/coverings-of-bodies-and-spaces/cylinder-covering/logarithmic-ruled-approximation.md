# Scaled hyperbolic ruled families on a $C^2$ rectangle have finite open-base covers at their projection cost

When the direction field has trace zero and negative determinant at every label of $D$ and is twice differentiable on a coordinate rectangle, scaling it by a constant small enough against the segment length gives a ruled family covered by finitely many cylinders with open bounded bases, at its projection cost plus any positive error.

**Theorem.** Let $X > 0$ and $k > 0$, let $D \subseteq \mathbb{R}^2$ be compact with boundary of measure zero, and let the field $v$ be $C^2$ on an open coordinate rectangle $\prod_i (a_i, b_i)$ containing $D$. Assume that at every $p \in D$ the differential has trace zero and negative determinant with

$$k\,X\sqrt{-\det Dv(p)} < 1 .$$

Then for every $\varepsilon > 0$ the [physical ruled family](ruled-families-and-cylinder-covers.md) $S_1(D, kv, X)$ of the scaled field has a finite cover by cylinders with open bounded bases, of cost at most

$$\int_D \left(1 + k^2\lVert v(p)\rVert^2\right)^{-1/2} dp + \varepsilon,$$

the projection cost $\int_D w(k\,v(p))\,dp$ of the scaled field.

This is the [open-base result](product-cell-ruled-approximation.md) for the field $kv$ with $h = 1$ and $M = X$: the trace and determinant conditions with $kX\sqrt{-\det Dv(p)} < 1$ say that $kv$ is hyperbolic at length $X$, being $C^2$ on an open rectangle containing $D$ gives $C^1$ near $D$, and the cost there is the integral above.

## Depends on

- [Cylinders, covers and ruled families](ruled-families-and-cylinder-covers.md)

## Proof depends on

- [Physical hyperbolic ruled families have finite parallelogram covers at their projection cost](physical-hyperbolic-ruled-approximation.md)

## Sources

- OpenAI Math, the Comparator challenge [`RuledCovering.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RuledCovering.lean) at commit `3344da59991ed94f9ba711217b29c1d760badfa6`: the clause `LogarithmicStatement` of `OAI.RuledApproximation.fullMain`, which this page states. The repository proves that theorem in [`Main.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/RuledCovering/Main.lean) at the same commit, this clause by `logarithmic` in [`SpecializedCover.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/RuledCovering/SpecializedCover.lean), which reads the trace and determinant conditions as hyperbolicity of the scaled field and enlarges the parallelogram bases to open ones; its Comparator configuration [`RuledCovering.json`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RuledCovering.json) names `OAI.RuledApproximation.fullMain` as the solution of the challenge and permits only the axioms `propext`, `Quot.sound` and `Classical.choice`. The solution's Lean sources, `Main.lean` and the modules under `lean/OAI/Geometry/RuledCovering` that it imports, carry no `sorry`; the `sorry` in the challenge file is its statement placeholder (read 12 December 2026).
