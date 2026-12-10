# Area enclosed by a Jordan curve as a line integral

The area of a plane region bounded by a regular piecewise $C^1$ closed curve, traversed with the region on its left, is the integral of $x\,dy$ along the curve.

Let $a<b$ and let $\gamma=(\gamma_1,\gamma_2):[a,b]\to\mathbb R^2$ be continuous, with $\gamma(a)=\gamma(b)$ and $\gamma$ injective on $[a,b)$. Suppose there are parameters $a=t_0<t_1<\dots<t_m=b$ such that on each interval $[t_{i-1},t_i]$ the restriction of $\gamma$ is continuously differentiable, with one-sided derivatives at the two ends, and its derivative never vanishes there. Let $D\subseteq\mathbb R^2$ be a bounded Lebesgue measurable set whose boundary is the image $\gamma([a,b])$ and which lies to the left of $\gamma$: for every $t\in[a,b]$ other than the $t_i$ there is $\delta>0$ such that

$$
\gamma(t)+\varepsilon\bigl(-\gamma_2'(t),\gamma_1'(t)\bigr)\in D\qquad\text{for all }0<\varepsilon<\delta.
$$

Then the area (two-dimensional Lebesgue measure) of $D$ is

$$
\operatorname{area}(D)=\int_a^b\gamma_1(t)\,\gamma_2'(t)\,dt=-\int_a^b\gamma_2(t)\,\gamma_1'(t)\,dt=\frac12\int_a^b\bigl(\gamma_1(t)\,\gamma_2'(t)-\gamma_2(t)\,\gamma_1'(t)\bigr)\,dt,
$$

where the integrands are defined except at the finitely many $t_i$.

## Proof depends on

- [Green's theorem](../../../../../Analysis/real-functions/multivariable-calculus/greens-theorem.md)

## Sources

- T. Shifrin, [*Differential Geometry: A First Course in Curves and Surfaces*](https://www.math.uga.edu/sites/default/files/inline-files/ShifrinDiffGeo.pdf#page=119), lecture notes, University of Georgia, version of April 2021, Appendix, §2: Green's Theorem for a region with its boundary oriented so that the region is on its left, Theorem 2.6, p. 117, and the three expressions for the area, Exercise A.2.5, p. 118.
- A. Treibergs, [*Inequalities that Imply the Isoperimetric Inequality*](https://www.math.utah.edu/~treiberg/isoperim/isop.pdf#page=13), lecture notes, University of Utah, version of March 4, 2002, §6, equation (10), p. 13: Green's theorem with $q=x$, $p=0$ for a region bounded by a piecewise $C^1$ curve.
