# Hyperbolic ruled families have finite parallelogram covers at their projection cost

Over a compact label set whose direction field is hyperbolic along the segments, the ruled family in the plain coordinates is covered by finitely many parallelogram cylinders of total base area as close to its projection cost as one likes.

**Theorem.** Let $D \subseteq \mathbb{R}^2$ be compact, let $L > 0$, and let the field $v$ be [$C^1$ near $D$](ruled-families-and-cylinder-covers.md) and [hyperbolic at every label of $D$ with length $L$](ruled-families-and-cylinder-covers.md). Then for every $\varepsilon > 0$ the [ruled family](ruled-families-and-cylinder-covers.md) $S(D, v, L)$ has a finite cover by parallelogram cylinders of cost at most

$$\int_D w(v(p))\,dp + \varepsilon .$$

No hypothesis on the boundary of $D$ is needed. The hyperbolicity asks for a *positive* $\lambda$, so a field whose differential vanishes, or squares to zero, is outside this statement; a related result, for $C^\infty$ fields whose differential squares to zero and in physical coordinates, is [the square-zero result](square-zero-ruled-approximation.md).

## Depends on

- [Cylinders, covers and ruled families](ruled-families-and-cylinder-covers.md)

## Proof depends on

- [Physical hyperbolic ruled families have finite parallelogram covers at their projection cost](physical-hyperbolic-ruled-approximation.md)

## Sources

- OpenAI Math, the Comparator challenge [`RuledCovering.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RuledCovering.lean) at commit `3344da59991ed94f9ba711217b29c1d760badfa6`: the clause `HyperbolicStatement` of `OAI.RuledApproximation.fullMain`, which this page states. The repository proves that theorem in [`Main.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/RuledCovering/Main.lean) at the same commit, this clause by `hyperbolic` in [`Hyperbolic.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/RuledCovering/Hyperbolic.lean), which applies the physical case at $h = 1$ through a cyclic permutation of the coordinates; its Comparator configuration [`RuledCovering.json`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RuledCovering.json) names `OAI.RuledApproximation.fullMain` as the solution of the challenge and permits only the axioms `propext`, `Quot.sound` and `Classical.choice`. The solution's Lean sources, `Main.lean` and the modules under `lean/OAI/Geometry/RuledCovering` that it imports, carry no `sorry`; the `sorry` in the challenge file is its statement placeholder (read 12 December 2026).
