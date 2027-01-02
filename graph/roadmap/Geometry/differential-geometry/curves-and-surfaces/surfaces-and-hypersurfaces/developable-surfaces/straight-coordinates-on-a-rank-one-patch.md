# Straight coordinates on a rank-one patch

Let $X:I\times J\to\mathbb R^3$ be a smooth regular surface chart on nonempty open intervals, with smooth unit normal $N$. Throughout the rectangle assume that the shape operator $S=-dN$ satisfies

$$
S X_u=0,\qquad S X_v=kX_v,\qquad k(u,v)\ne 0.
$$

Suppose $|X_u(u,v_*)|=1$ for every $u\in I$ at some $v_*\in J$. Then $|X_u|=1$ and $X_{uu}=0$ on the whole rectangle. For any fixed $u_0\in I$, write $U(v)=X_u(u_0,v)$. The unit-speed rulings and their transverse velocities have the form

$$
X(u,v)=X(u_0,v)+(u-u_0)U(v),\qquad
X_v(u,v)=X_v(u_0,v)+(u-u_0)U'(v).
$$

## Depends on

- [Smooth regular surface chart](../smooth-embedded-surface-patches/is-surface-chart.md): use the regular chart on $I\times J$.
- [Second fundamental form, shape operator, and curvatures of a surface](../smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/second-fundamental-form-and-gauss-map.md): use the convention $S=-dN$ for the chosen normal.

## Proof depends on

- [The principal frame is constant along each zero-curvature line](principal-frame-along-a-ruling.md): fix the direction of $X_u$ along each $u$-curve.
- [The speed of the rulings is independent of the transverse coordinate](speed-across-principal-rulings.md): propagate the unit-speed condition to all the rulings.
- [Mean value theorem for real functions](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): compare the coordinate functions with the straight parametrization using their $u$-derivatives.
- [Derivative of a product of functions with values in a normed algebra](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): differentiate the parametrization in $v$, holding $u$ and $u_0$ fixed.

## Related results

See [Straight segments and a test for flatness](ruled-patches.md) for the local ruled-patch convention, with no completeness assumption.

Exercise 10.12(d) concerns the reciprocal curvature: for fixed $v$, $1/k(u,v)$ is affine in the arclength coordinate $u$, possibly constant. This uses the same normalization. The rank assumption is essential to distinguish the direction: at a point where $S=0$, every tangent vector is in its kernel. Vanishing Gaussian curvature at just one point is not the rectangle hypothesis.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*](https://arxiv.org/abs/2012.11814v7), third printing, December 31, 2025, §10D, Exercise 10.12(a)–(d), p. 97, and semisolutions (c)–(d), p. 196 (zero second derivative and affine transverse velocity).
- F. Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), Université Paris-Saclay, 2025–26, §8.4, pp. 333–335 (vanishing Gaussian curvature versus vanishing second form).
