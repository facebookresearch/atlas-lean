# Isoperimetric inequality for piecewise $C^1$ Jordan curves

A regular piecewise $C^1$ simple closed plane curve, whose length is the integral of its speed, encloses a region of area at most $L^2/(4\pi)$, the area of the circle with the same length $L$.

Let $a<b$ and let $\gamma=(\gamma_1,\gamma_2):[a,b]\to\mathbb R^2$ be a regular piecewise $C^1$ Jordan curve in the Euclidean plane: $\gamma$ is continuous, $\gamma(a)=\gamma(b)$, $\gamma$ is injective on $[a,b)$, and there are parameters $a=t_0<t_1<\dots<t_m=b$ such that on each interval $[t_{i-1},t_i]$ the restriction of $\gamma$ is continuously differentiable, with one-sided derivatives at the two ends, and its derivative never vanishes there. Let

$$
L=\int_a^b\|\gamma'(t)\|\,dt
$$

be the length of $\gamma$, with $\|\cdot\|$ the Euclidean norm; the integrand is defined except at the finitely many $t_i$. By the Jordan curve theorem the complement of the image $\gamma([a,b])$ has exactly one bounded connected component $\Omega$. Let $A$ be the area (two-dimensional Lebesgue measure) of $\Omega$. Then

$$
4\pi A\le L^2.
$$

Equality holds exactly for circles ([Equality in the isoperimetric inequality only for circles](equality-only-for-circles.md)). A formulation for Lipschitz parametrisations, with the length measured as one-dimensional Hausdorff measure, is the [isoperimetric inequality](../../../../convex-geometry/convex-bodies/extremal-volume-and-area-bounds/isoperimetric-inequality.md) in convex geometry.

Sources:

- T. Shifrin, *Differential Geometry: A First Course in Curves and Surfaces*, lecture notes, University of Georgia, version of April 2021, [Chapter 1, §3.3, Theorem 3.10 and its proof for simple closed curves in the chapter’s $C^3$ setting, pp. 30–31](https://www.math.uga.edu/sites/default/files/inline-files/ShifrinDiffGeo.pdf#page=32).
- A. Treibergs, *Inequalities that Imply the Isoperimetric Inequality*, lecture notes, University of Utah, version of March 4, 2002, the Isoperimetric Inequality for regions bounded by a piecewise $C^1$ curve, p. 2, and Hurwitz's proof, §6, pp. 13–14 (not read; unverified).
- As stated in J. Booher, [*Action, Minkowski Addition, and Two Proofs of the Isoperimetric Inequality*, Theorem 1, p. 1](https://www.math.canterbury.ac.nz/~j.booher/expos/isoperimetric_promys.pdf#page=1), 28 July 2010: a piecewise $C^1$ closed plane curve of length $L$ enclosing area $A$ satisfies $4\pi A\le L^2$.

## Depends on

- [Jordan curve theorem](../../../../../Topology/not-yet-classified/jordan-curve-separation.md)
- [Equality in the isoperimetric inequality only for circles](equality-only-for-circles.md)

## Proof depends on

- [Area enclosed by a Jordan curve as a line integral](enclosed-area-as-a-line-integral.md)
- [Wirtinger's inequality for periodic functions](wirtinger-inequality-for-periodic-functions.md)
