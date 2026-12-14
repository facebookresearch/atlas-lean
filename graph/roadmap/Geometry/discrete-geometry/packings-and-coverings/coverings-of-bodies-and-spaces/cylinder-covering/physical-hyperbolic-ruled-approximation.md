# Physical hyperbolic ruled families have finite parallelogram covers at their projection cost

A ruled family in physical coordinates, over a compact label set whose direction field is hyperbolic along the segments, is covered by finitely many parallelogram cylinders whose total base area exceeds its projection cost by as little as one likes, and the same holds after any rigid motion of space.

**Theorem.** Let $h > 0$ and $L > 0$, let $D \subseteq \mathbb{R}^2$ be compact, and let the field $v$ be [$C^1$ near $D$](ruled-families-and-cylinder-covers.md) and [hyperbolic at every label of $D$ with length $L$](ruled-families-and-cylinder-covers.md). Then for every $\varepsilon > 0$ and every isometry $F$ of $\mathbb{R}^3$, the image $F(S_h(D, v, L))$ of the [physical ruled family](ruled-families-and-cylinder-covers.md) has a finite cover by parallelogram cylinders of cost at most

$$h\int_D w_h(v(p))\,dp + \varepsilon .$$

No hypothesis on the boundary of $D$ is needed, and the isometry is arbitrary, so the same bound holds in every position of the family in space.

## Depends on

- [Cylinders, covers and ruled families](ruled-families-and-cylinder-covers.md)

## Proof depends on

None.

## Sources

- OpenAI Math, the Comparator challenge [`RuledCovering.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RuledCovering.lean) at commit `3344da59991ed94f9ba711217b29c1d760badfa6`: the clause `PhysicalHyperbolicStatement` of `OAI.RuledApproximation.fullMain`, which this page states. The repository proves that theorem in [`Main.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/RuledCovering/Main.lean) at the same commit, this clause by `physicalHyperbolic` in [`Hyperbolic.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/RuledCovering/Hyperbolic.lean); its Comparator configuration [`RuledCovering.json`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RuledCovering.json) names `OAI.RuledApproximation.fullMain` as the solution of the challenge and permits only the axioms `propext`, `Quot.sound` and `Classical.choice`. The solution's Lean sources, `Main.lean` and the modules under `lean/OAI/Geometry/RuledCovering` that it imports, carry no `sorry`; the `sorry` in the challenge file is its statement placeholder (read 12 December 2026).
