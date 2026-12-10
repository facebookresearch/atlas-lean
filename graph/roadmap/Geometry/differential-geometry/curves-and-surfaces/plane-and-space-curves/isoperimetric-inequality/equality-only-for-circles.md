# Equality in the isoperimetric inequality only for circles

Among simple closed plane curves of a given length, only circles enclose the largest area allowed by the isoperimetric inequality.

Let $a<b$ and let $\gamma=(\gamma_1,\gamma_2):[a,b]\to\mathbb R^2$ be a regular piecewise $C^1$ Jordan curve in the Euclidean plane: $\gamma$ is continuous, $\gamma(a)=\gamma(b)$, $\gamma$ is injective on $[a,b)$, and there are parameters $a=t_0<t_1<\dots<t_m=b$ such that on each interval $[t_{i-1},t_i]$ the restriction of $\gamma$ is continuously differentiable, with one-sided derivatives at the two ends, and its derivative never vanishes there. Let $L=\int_a^b\|\gamma'(t)\|\,dt$ be its length, with $\|\cdot\|$ the Euclidean norm, let $\Omega$ be the bounded connected component of $\mathbb R^2\setminus\gamma([a,b])$ given by the Jordan curve theorem, and let $A$ be the area (two-dimensional Lebesgue measure) of $\Omega$. Then

$$
4\pi A=L^2
$$

if and only if the image $\gamma([a,b])$ is a circle $\{p\in\mathbb R^2:\|p-c\|=r\}$ for some centre $c\in\mathbb R^2$ and radius $r>0$. In that case $r=L/(2\pi)$.

## Depends on

- [Jordan curve theorem](../../../../../Topology/not-yet-classified/jordan-curve-separation.md)
- [Length of a $C^1$ curve](../../../../../Analysis/real-functions/multivariable-calculus/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Proof depends on

- [Area enclosed by a Jordan curve as a line integral](enclosed-area-as-a-line-integral.md)
- [Wirtinger's inequality for periodic functions](wirtinger-inequality-for-periodic-functions.md)

## Sources

- T. Shifrin, [*Differential Geometry: A First Course in Curves and Surfaces*](https://www.math.uga.edu/sites/default/files/inline-files/ShifrinDiffGeo.pdf#page=32), lecture notes, University of Georgia, version of April 2021, Chapter 1, §3.3, Theorem 3.10 (equality holds if and only if the curve is a circle) and the end of its proof, pp. 30–31.
- A. Treibergs, [*Inequalities that Imply the Isoperimetric Inequality*](https://www.math.utah.edu/~treiberg/isoperim/isop.pdf#page=2), lecture notes, University of Utah, version of March 4, 2002: the equality case of the Isoperimetric Inequality, p. 2, and the end of Hurwitz's proof, §6, pp. 13–14, which identifies the curve as a circle of radius $L/(2\pi)$.
