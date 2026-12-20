# Testing a lifted property in chosen compatible charts

Let $M,M'$ be topological spaces charted on topological model spaces $H,H'$, with structure groupoids $G,G'$ on the models. Let $P$ be a locally invariant predicate for $G,G'$ on a function between the models, a subset of the source model and a point. Fix $g:M\to M'$, a subset $S\subseteq M$ and $x\in M$. Choose charts $e,d$ in the respective maximal atlases, with $x$ in the domain of $e$ and $g(x)$ in the domain of $d$.

The lifted property within $S$ at $x$ means continuity there within $S$ together with the test of $P$ in the preferred source and target charts. This is equivalent to continuity of $g$ within $S$ at $x$ together with the following test in the chosen charts:

$$P\bigl(d\circ g\circ e^{-1},\;\{z\in H:e^{-1}(z)\in S\},\; e(x)\bigr).$$

The chart functions here use their total representatives.

## Sources

- Mathlib, [`StructureGroupoid.LocalInvariantProp.liftPropWithinAt_indep_chart`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/LocalInvariantProperties.lean#L316 "StructureGroupoid.LocalInvariantProp.liftPropWithinAt_indep_chart").
