# Almost-sure directional transience implies ballisticity

The following is claimed in the openai/math directional ballisticity formal development (revision 3344da59).

Let $d\ge2$. Use the [annealed nearest-neighbor walk in an independently sampled fixed environment](nearest-neighbor-environment-law.md), with row law $\nu$ uniformly elliptic: for some $\kappa>0$ all $2d$ transition probabilities are at least $\kappa$, almost surely under $\nu$. Let $\ell\in\mathbb R^d$ have $\langle\ell,\ell\rangle=1$. If $\langle X_n,\ell\rangle\to+\infty$ almost surely under the annealed law from zero, there exists a deterministic $v\in\mathbb R^d$ with $\langle v,\ell\rangle>0$ such that $X_n/n\to v$ almost surely.

**Conventions.** Use the fixed-environment trajectory law, a common ellipticity constant, and convergence of the rescaled positions in the finite product topology.

## Depends on

- [IID nearest-neighbor environments and the annealed path law](nearest-neighbor-environment-law.md)

## Proof depends on

- [A signed coordinate direction of transience](signed-coordinate-direction-of-transience.md)
- [I.i.d. regeneration words under the no-drop law](iid-regeneration-words.md)
- [Finite mean duration of a coordinate regeneration word](finite-mean-coordinate-regeneration-duration.md)
- [Velocity from regeneration words of finite mean duration](regeneration-law-of-large-numbers.md)
- [Positive projection of the velocity on the direction of transience](velocity-projection-on-direction-of-transience.md)

## Sources

- [Claimed statement: `DirectionalBallisticity.lean`, lines 95–97](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DirectionalBallisticity.lean#L95-L97); [its statement `MainStatement`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DirectionalBallisticity.lean#L89-L93).
- [Claimed proof of `OAI.DirectionalTransience.directional_transience_implies_ballisticity`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Main.lean#L25-L27), through [claimed proof of `directional_transience_implies_ballisticity_unit`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Renewal/VelocityWords.lean#L152-L162) and [claimed proof of `signed_coordinate_ballisticity`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Renewal/VelocityWords.lean#L75-L80).
- [Scope of the source formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/220.md)
- [Accompanying manuscript: Directional transience implies ballisticity](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Directional-transience-implies-ballisticity-September-23-2026/paper.pdf); [Theorem 1.1, p. 3](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Directional-transience-implies-ballisticity-September-23-2026/paper.pdf#page=3), claimed (preprint, 23 Sep 2026).
