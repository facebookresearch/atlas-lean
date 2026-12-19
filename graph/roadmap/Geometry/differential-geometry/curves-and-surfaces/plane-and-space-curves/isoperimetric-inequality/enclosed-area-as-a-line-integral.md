# Area enclosed by a Jordan curve as a line integral

The area of the region bounded by a regular piecewise $C^1$ simple closed plane curve, traversed with the region on its left, is the integral of $x\,dy$ along the curve.

Let $a<b$ and let $\gamma=(\gamma_1,\gamma_2):[a,b]\to\mathbb R^2$ be a regular piecewise $C^1$ Jordan curve in the Euclidean plane: $\gamma$ is continuous, $\gamma(a)=\gamma(b)$, $\gamma$ is injective on $[a,b)$, and there are parameters $a=t_0<t_1<\dots<t_m=b$ such that on each interval $[t_{i-1},t_i]$ the restriction of $\gamma$ is continuously differentiable, with one-sided derivatives at the two ends, and its derivative never vanishes there. Let $\Omega$ be the bounded connected component of $\mathbb R^2\setminus\gamma([a,b])$ given by the Jordan curve theorem, and suppose $\gamma$ is positively oriented, that is, traversed with $\Omega$ on its left: for every $t\in[a,b]$ other than the $t_i$ there is $\delta>0$ such that

$$
\gamma(t)+\varepsilon\bigl(-\gamma_2'(t),\gamma_1'(t)\bigr)\in\Omega\qquad\text{for all }0<\varepsilon<\delta.
$$

Then the area (two-dimensional Lebesgue measure) of $\Omega$ is

$$
\operatorname{area}(\Omega)=\int_a^b\gamma_1(t)\,\gamma_2'(t)\,dt=-\int_a^b\gamma_2(t)\,\gamma_1'(t)\,dt=\frac12\int_a^b\bigl(\gamma_1(t)\,\gamma_2'(t)-\gamma_2(t)\,\gamma_1'(t)\bigr)\,dt,
$$

where the integrands are defined except at the finitely many $t_i$.

Sources:

- T. Shifrin, *Differential Geometry: A First Course in Curves and Surfaces*, lecture notes, University of Georgia, version of April 2021, Appendix, §2: [Green's Theorem for a region whose boundary is oriented with the region on its left, Theorem 2.6, p. 117](https://www.math.uga.edu/sites/default/files/inline-files/ShifrinDiffGeo.pdf#page=119), and [the three area identities, posed as an exercise in A.2.5, p. 118](https://www.math.uga.edu/sites/default/files/inline-files/ShifrinDiffGeo.pdf#page=120).
- A. Treibergs, *Inequalities that Imply the Isoperimetric Inequality*, lecture notes, University of Utah, version of March 4, 2002, §6, equation (10), p. 13 (not read; unverified).
- D. Adams, *MTH 255 Notes*, [§13.4.1, positive orientation, p. 1, and the unnumbered corollary after Example 1, p. 2](https://www.pcc.edu/staff/damien-adams1/wp-content/uploads/sites/341/2022/09/13-4_GreensTheorem.pdf#page=2), states all three area integrals for a positively oriented, piecewise-smooth, simple closed curve. See also [§13.2, pp. 2–3](https://www.pcc.edu/staff/damien-adams1/wp-content/uploads/sites/341/2022/09/Line_Integrals.pdf#page=2) for the finite pieces and the parametrised line integrals, and [*MTH 254 Guided Notes*, Part 2, p. 46 (PDF p. 14)](https://www.pcc.edu/staff/damien-adams1/wp-content/uploads/sites/341/2025/04/MTH-254-Guided-Notes-Part-2.pdf#page=14) for the definition of a smooth parametrisation by a continuous, nonzero derivative.

## Depends on

- [Jordan curve theorem](../../../../../Topology/not-yet-classified/jordan-curve-separation.md)

## Proof depends on

- [Green's theorem](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/greens-theorem.md)
