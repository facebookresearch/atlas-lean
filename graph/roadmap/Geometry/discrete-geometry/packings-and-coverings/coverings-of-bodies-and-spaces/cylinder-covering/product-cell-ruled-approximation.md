# Physical hyperbolic ruled families have finite open-base covers at their projection cost

Over a compact label set with boundary of measure zero, the parallelogram bases of the physical hyperbolic cover can be replaced by open bounded ones at the same cost up to any positive error.

**Theorem.** Let $h > 0$ and $M > 0$, let $D \subseteq \mathbb{R}^2$ be compact with boundary of measure zero, and let the field $v$ be [$C^1$ near $D$](ruled-families-and-cylinder-covers.md) and [hyperbolic at every label of $D$ with length $M$](ruled-families-and-cylinder-covers.md). Then for every $\varepsilon > 0$ the [physical ruled family](ruled-families-and-cylinder-covers.md) $S_h(D, v, M)$ has a finite cover by cylinders with open bounded bases, of cost at most

$$h\int_D w_h(v(p))\,dp + \varepsilon .$$

Against [the parallelogram form](physical-hyperbolic-ruled-approximation.md) this asks the boundary of $D$ to be null and gives bases that are open, bounded and measurable rather than closed parallelograms; the cost bound is the same, and it is stated for $S_h(D, v, M)$ in its given position, not for its images under isometries.

## Depends on

- [Cylinders, covers and ruled families](ruled-families-and-cylinder-covers.md)

## Proof depends on

- [Physical hyperbolic ruled families have finite parallelogram covers at their projection cost](physical-hyperbolic-ruled-approximation.md)

## Sources

- OpenAI Math, the Comparator challenge [`RuledCovering.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RuledCovering.lean) at commit `3344da59991ed94f9ba711217b29c1d760badfa6`: the clause `ProductCellStatement` of `OAI.RuledApproximation.fullMain`, which this page states. The repository proves that theorem in [`Main.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/RuledCovering/Main.lean) at the same commit, this clause by `productCell` in [`SpecializedCover.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/RuledCovering/SpecializedCover.lean), which enlarges the parallelogram bases of the physical hyperbolic cover to open ones; its Comparator configuration [`RuledCovering.json`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RuledCovering.json) names `OAI.RuledApproximation.fullMain` as the solution of the challenge and permits only the axioms `propext`, `Quot.sound` and `Classical.choice`. The solution's Lean sources, `Main.lean` and the modules under `lean/OAI/Geometry/RuledCovering` that it imports, carry no `sorry`; the `sorry` in the challenge file is its statement placeholder (read 12 December 2026).
