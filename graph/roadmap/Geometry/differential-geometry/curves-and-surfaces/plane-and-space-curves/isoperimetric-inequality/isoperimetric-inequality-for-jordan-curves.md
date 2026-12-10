# Isoperimetric inequality for plane curves

A simple closed plane curve of length $L$ encloses a region of area at most $L^2/(4\pi)$, the area of the circle with the same length.

Let $a<b$ and let $\gamma=(\gamma_1,\gamma_2):[a,b]\to\mathbb R^2$ be a regular piecewise $C^1$ Jordan curve in the Euclidean plane: $\gamma$ is continuous, $\gamma(a)=\gamma(b)$, $\gamma$ is injective on $[a,b)$, and there are parameters $a=t_0<t_1<\dots<t_m=b$ such that on each interval $[t_{i-1},t_i]$ the restriction of $\gamma$ is continuously differentiable, with one-sided derivatives at the two ends, and its derivative never vanishes there. Let

$$
L=\int_a^b\|\gamma'(t)\|\,dt
$$

be the length of $\gamma$, with $\|\cdot\|$ the Euclidean norm; the integrand is defined except at the finitely many $t_i$. By the Jordan curve theorem the complement of the image $\gamma([a,b])$ has exactly one bounded connected component $\Omega$. Let $A$ be the area (two-dimensional Lebesgue measure) of $\Omega$. Then

$$
4\pi A\le L^2.
$$

Equality holds exactly for circles ([Equality in the isoperimetric inequality only for circles](equality-only-for-circles.md)).

## Depends on

- [Jordan curve theorem](../../../../../Topology/not-yet-classified/jordan-curve-separation.md)
- [Length of a $C^1$ curve](../../../../../Analysis/real-functions/multivariable-calculus/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Proof depends on

- [Area enclosed by a Jordan curve as a line integral](enclosed-area-as-a-line-integral.md)
- [Wirtinger's inequality for periodic functions](wirtinger-inequality-for-periodic-functions.md)

## Sources

- T. Shifrin, [*Differential Geometry: A First Course in Curves and Surfaces*](https://www.math.uga.edu/sites/default/files/inline-files/ShifrinDiffGeo.pdf#page=32), lecture notes, University of Georgia, version of April 2021, Chapter 1, §3.3, Theorem 3.10 and its proof (after E. Schmidt), pp. 30–31.
- A. Treibergs, [*Inequalities that Imply the Isoperimetric Inequality*](https://www.math.utah.edu/~treiberg/isoperim/isop.pdf#page=2), lecture notes, University of Utah, version of March 4, 2002: the Isoperimetric Inequality for regions bounded by a piecewise $C^1$ curve, p. 2, and Hurwitz's proof, §6, pp. 13–14.
