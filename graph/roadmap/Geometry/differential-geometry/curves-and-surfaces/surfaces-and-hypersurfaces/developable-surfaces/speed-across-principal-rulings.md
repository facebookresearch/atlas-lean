# The speed of the rulings is independent of the transverse coordinate

Let $X:I\times J\to\mathbb R^3$ be a smooth regular surface chart on nonempty open intervals, with smooth unit normal $N$. Throughout the rectangle assume that the shape operator $S=-dN$ satisfies

$$
S X_u=0,\qquad S X_v=kX_v,\qquad k(u,v)\ne 0.
$$

Then $\partial_v |X_u|^2=0$ everywhere. For each $u\in I$ the speed $|X_u(u,v)|$ is independent of $v$. In particular, if one $v_*\in J$ satisfies $|X_u(u,v_*)|=1$ for all $u\in I$, then $|X_u|=1$ on the entire rectangle.

## Depends on

- [Smooth regular surface chart](../smooth-embedded-surface-patches/is-surface-chart.md): use the regular chart on $I\times J$.
- [Second fundamental form, shape operator, and curvatures of a surface](../smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/second-fundamental-form-and-gauss-map.md): use the convention $S=-dN$ for the chosen normal.

## Proof depends on

- [The principal frame is constant along each zero-curvature line](principal-frame-along-a-ruling.md): use $X_u\perp X_v$ and $X_{uu}\parallel X_u$.
- [Derivative of a product of functions with values in a normed algebra](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): differentiate the scalar products $X_u\cdot X_v$ and $X_u\cdot X_u$ componentwise.
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): interchange the two derivatives of each component of $X$ locally.
- [Mean value theorem for real functions](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): hold $u$ fixed and compare any two values in $J$.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*](https://arxiv.org/abs/2012.11814v7), third printing, December 31, 2025, §10D, Exercise 10.12(c), p. 97, and semisolution (c), p. 196, which computes the transverse derivative of the squared speed before using the normalization.
