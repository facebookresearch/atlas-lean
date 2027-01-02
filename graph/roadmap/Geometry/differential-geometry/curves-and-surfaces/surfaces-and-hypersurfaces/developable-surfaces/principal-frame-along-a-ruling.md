# The principal frame is constant along each zero-curvature line

Let $X:I\times J\to\mathbb R^3$ be a smooth regular surface chart on nonempty open intervals, with smooth unit normal $N$. Throughout the rectangle assume that the shape operator $S=-dN$ satisfies

$$
S X_u=0,\qquad S X_v=kX_v,\qquad k(u,v)\ne 0.
$$

Put $U=X_u/|X_u|$ and $V=X_v/|X_v|$. The vectors $U,V,N$ form an orthonormal frame. At fixed $v$ all three are constant as vectors in $\mathbb R^3$. In particular the $u$-curve traces an interval of a straight line, and $X_{uu}$ is parallel to $X_u$. No unit-speed condition is needed for the direction.

## Depends on

- [Smooth regular surface chart](../smooth-embedded-surface-patches/is-surface-chart.md): use the regular chart on $I\times J$.
- [Second fundamental form, shape operator, and curvatures of a surface](../smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/second-fundamental-form-and-gauss-map.md): use the convention $S=-dN$ for the chosen normal.

## Proof depends on

- [Mean value theorem for real functions](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): use $N_u=0$ componentwise on any closed subinterval of $I$; apply the same test to the components of $X$ perpendicular to the fixed direction.
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): use $N_{vu}=N_{uv}=0$ componentwise, locally, so that $N_v$ is constant along each $u$-line.
- [Intermediate value theorem](../../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): with $v$ fixed, use $N_v=-kX_v\ne 0$ to fix the line of $V$. A continuous unit vector on this line cannot switch sign. Apply the same argument to $U$ on the common perpendicular of $N$ and $V$.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*](https://arxiv.org/abs/2012.11814v7), third printing, December 31, 2025, §10B, pp. 92–93, §10D, Theorem 10.4 and Corollary 10.6, pp. 94–95, and Exercise 10.12(a)–(c), p. 97, with the semisolutions on p. 196. The frame argument and parallelism precede the use of unit speed.
