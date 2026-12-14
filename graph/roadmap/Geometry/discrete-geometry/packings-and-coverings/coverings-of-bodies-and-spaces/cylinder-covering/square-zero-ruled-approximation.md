# Square-zero ruled families have finite square-tile covers at their weighted projection integral

When the differential of a smooth direction field squares to zero at every label, the ruled family over a compact label set is covered by auxiliary cylinders on finitely many square tiles whose weighted total area is as close to the weighted projection integral $\int_D w_h(G(b))\,db$ as one likes, and the same tiles serve two families of parallelogram cylinders at every height.

**Theorem.** Let $D \subseteq \mathbb{R}^2$ be compact and let the field $G$ be $C^{\infty}$ on an open set containing $D$, with $DG(b)^2 = 0$ at every $b \in D$. Then for all $h > 0$ and $\varepsilon > 0$ there are finitely many [square tiles](ruled-families-and-cylinder-covers.md) $T_i$ and slopes $g_i \in \mathbb{R}^2$ whose auxiliary cylinders $U_i = \{(s, b + sg_i) : s \in \mathbb{R},\ b \in T_i\}$ cover the [physical ruled family](ruled-families-and-cylinder-covers.md) $S_1(D, G, 1)$, with

$$\sum_i |T_i|\,w_h(g_i) \le \int_D w_h(G(b))\,db + \varepsilon,$$

where $|T_i|$ is the area of the tile. Moreover, for every $a \in \mathbb{R}$ the images of those same cylinders under $(x, y, z) \mapsto (x, y, hz)$ and under $(x, y, z) \mapsto (y, x, h(a - z))$ are carriers of parallelogram cylinders, each of area $h\,|T_i|\,w_h(g_i)$.

The tiles and slopes are chosen before $a$: one family serves every height at once. The hypothesis $DG(b)^2 = 0$ allows an unrestricted shear and includes a vanishing differential, which the [hyperbolic result](hyperbolic-ruled-approximation.md) excludes.

## Depends on

- [Cylinders, covers and ruled families](ruled-families-and-cylinder-covers.md)

## Proof depends on

None.

## Sources

- OpenAI Math, the Comparator challenge [`RuledCovering.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RuledCovering.lean) at commit `3344da59991ed94f9ba711217b29c1d760badfa6`: the clause `NilpotentStatement` of `OAI.RuledApproximation.fullMain`, which this page states. The repository proves that theorem in [`Main.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/RuledCovering/Main.lean) at the same commit, this clause by `nilpotent` in [`Nilpotent.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/RuledCovering/Nilpotent.lean); its Comparator configuration [`RuledCovering.json`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RuledCovering.json) names `OAI.RuledApproximation.fullMain` as the solution of the challenge and permits only the axioms `propext`, `Quot.sound` and `Classical.choice`. The solution's Lean sources, `Main.lean` and the modules under `lean/OAI/Geometry/RuledCovering` that it imports, carry no `sorry`; the `sorry` in the challenge file is its statement placeholder (read 12 December 2026).
