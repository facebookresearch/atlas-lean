# Regular heights and exceptional plane slices

For a smooth boundaryless surface in three-space and a fixed unit direction, almost every plane perpendicular to that direction cuts the surface transversely or misses it. A critical slice need not be a curve: even a proper smooth graph can meet a plane in an arbitrarily prescribed nonempty closed subset of that plane.

## Expansion

- For a unit vector $e$, show that the height $h(p)=e\cdot p$ is critical at $p$ exactly when $e$ is perpendicular to both chart velocities at $p$. At a noncritical point, show that the slice is locally a smooth curve with tangent line through $p$ in direction $T_pS\cap e^\perp$, where $T_pS$ is the linear plane spanned by the chart velocities and $e^\perp=\{v\in\mathbb R^3:e\cdot v=0\}$.
- Apply the [regular-level lemma](almost-every-level-is-regular.md) to height and use the local height criterion to show that every plane perpendicular to $e$ has arbitrarily close parallel translates that meet the surface transversely or miss it.
- For the ring torus of major radius two and minor radius one about the $z$-axis, show that the height $x$ has critical values $-3,-1,1,3$. The slices $x=\pm3$ are singletons, and at each of $x=\pm1$ two smooth arcs cross. The regular slices have two components when $|c|<1$, one when $1<|c|<3$, and none when $|c|>3$. Each nonempty regular component is a smooth simple closed curve, not necessarily a round circle.
- For every closed subset $K$ of the horizontal plane, obtain a nonnegative smooth function on the entire plane whose zero set is exactly $K$. Show that its entire graph is proper and meets the horizontal plane exactly in $K$, that the height differential on the graph vanishes along $K$, and that when $K=\varnothing$ the slice is empty and zero is a regular value.

## Depends on

- [First-order contact and differentiation along a sheet](contact-and-velocity.md)
- [Where surface coordinates break down](coordinates-and-singular-images.md)

## Proof depends on


- [Sard's theorem for maps into Euclidean space](../../../differentiable-manifolds/differential-topology/sard-s-theorem/sard-theorem.md)
- [Implicit function theorem](../../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [Almost every level of a smooth surface function is regular](almost-every-level-is-regular.md)

## Sources

- A. Petrunin and S. Zamora Barrera, *What is differential geometry?: curves and surfaces*, v7, [§9G, Lemma 9.13, Exercise 9.14, Corollary 9.15, pp. 89–90; hint on p. 195](https://arxiv.org/pdf/2012.11814v7#page=89).
- F. Paulin, *Géométrie différentielle élémentaire*, ENS, 2006–2007, [Exercise E.24, p. 40 (height on the ring torus)](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=40).
- For the nonnegative height with prescribed nonzero set, Mathlib, [`IsOpen.exists_contDiff_support_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/BumpFunction/FiniteDimension.lean#L81-L84).
