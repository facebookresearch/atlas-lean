# Equality in the isoperimetric inequality only for circles

Among regular piecewise $C^1$ simple closed plane curves of a given length, measured as the integral of the speed, only circles enclose the largest area allowed by the isoperimetric inequality.

Let $a<b$ and let $\gamma=(\gamma_1,\gamma_2):[a,b]\to\mathbb R^2$ be a regular piecewise $C^1$ Jordan curve in the Euclidean plane: $\gamma$ is continuous, $\gamma(a)=\gamma(b)$, $\gamma$ is injective on $[a,b)$, and there are parameters $a=t_0<t_1<\dots<t_m=b$ such that on each interval $[t_{i-1},t_i]$ the restriction of $\gamma$ is continuously differentiable, with one-sided derivatives at the two ends, and its derivative never vanishes there. Let $L=\int_a^b\|\gamma'(t)\|\,dt$ be its length, with $\|\cdot\|$ the Euclidean norm, let $\Omega$ be the bounded connected component of $\mathbb R^2\setminus\gamma([a,b])$ given by the Jordan curve theorem, and let $A$ be the area (two-dimensional Lebesgue measure) of $\Omega$. Then

$$
4\pi A=L^2
$$

if and only if the image $\gamma([a,b])$ is a circle $\{p\in\mathbb R^2:\|p-c\|=r\}$ for some centre $c\in\mathbb R^2$ and radius $r>0$. In that case $r=L/(2\pi)$.

A formulation for Lipschitz parametrisations, with the length measured as one-dimensional Hausdorff measure, is part of the [isoperimetric inequality](../../../../convex-geometry/convex-bodies/extremal-volume-and-area-bounds/isoperimetric-inequality.md) in convex geometry.

Sources:

- T. Shifrin, *Differential Geometry: A First Course in Curves and Surfaces*, lecture notes, University of Georgia, version of April 2021, [Chapter 1, §3.3, Theorem 3.10 and the end of its proof: the equality case in the chapter’s $C^3$ setting, pp. 30–31](https://www.math.uga.edu/sites/default/files/inline-files/ShifrinDiffGeo.pdf#page=32).
- A. Treibergs, *Inequalities that Imply the Isoperimetric Inequality*, lecture notes, University of Utah, version of March 4, 2002, p. 2, and the end of Hurwitz's proof, §6, pp. 13–14, for the radius $L/(2\pi)$ (not read; unverified).
- As stated in J. Booher, [*Action, Minkowski Addition, and Two Proofs of the Isoperimetric Inequality*, Theorem 1, p. 1](https://www.math.canterbury.ac.nz/~j.booher/expos/isoperimetric_promys.pdf#page=1), 28 July 2010: in the piecewise $C^1$ setting, equality holds if and only if the curve is a circle.

## Depends on

- [Jordan curve theorem](../../../../../Topology/not-yet-classified/jordan-curve-separation.md)

## Proof depends on

- [Area enclosed by a Jordan curve as a line integral](enclosed-area-as-a-line-integral.md)
- [Wirtinger's inequality for periodic functions](wirtinger-inequality-for-periodic-functions.md)
