# Transitive action

An action of a group (or monoid) $G$ on a set $X$ is *transitive* if for all $x, y \in X$ there is $g \in G$ with $g \cdot x = y$; that is, any point can be moved to any other. Here the empty set counts as acted on transitively; some authors require $X \ne \varnothing$. Mathlib calls this property *pretransitive*; in its convention a transitive action is a pretransitive action on a nonempty set.

**Remark (not part of the linked definition).** For nonempty $X$, this is equivalent to every [orbit](orbit.md) being $X$; for a group action, equivalently there is a single orbit. The first equivalence follows by writing membership in an orbit as $y=g\cdot x$.

## Sources

- At the Mathlib revision below, `MulAction.mem_orbit_iff` in `Mathlib.GroupTheory.GroupAction.Defs` and `MulAction.orbit_eq_univ` in `Mathlib.GroupTheory.GroupAction.Basic` give the orbit formulation. For a group acting on a nonempty set, `MulAction.pretransitive_iff_unique_quotient_of_nonempty` in the latter module states the one-orbit criterion.
- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, p. 59.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`MulAction.IsPretransitive`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Pretransitive.lean#L60 "MulAction.IsPretransitive"), in `Mathlib.Algebra.Group.Action.Pretransitive`.
