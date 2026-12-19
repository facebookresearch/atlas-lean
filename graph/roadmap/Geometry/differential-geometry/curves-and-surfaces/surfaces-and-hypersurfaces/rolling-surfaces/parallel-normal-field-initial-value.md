# A parallel normal field through each initial vector

**Theorem (Robbin and Salamon, §3.1, normal-bundle extension of Theorem 3.3, p. 141).** Let $M\subset\mathbb R^n$ be a smooth submanifold, let $I\subset\mathbb R$ be an interval, and let $\gamma:I\to M$ be smooth. Write $N(t)=(T_{\gamma(t)}M)^\perp$ and let $P_{N(t)}:\mathbb R^n\to N(t)$ be orthogonal projection. For every $s\in I$ and $v\in N(s)$ there is a unique smooth field $w:I\to\mathbb R^n$ such that $w(t)\in N(t)$ and $P_{N(t)}\dot w(t)=0$ for every $t\in I$, with $w(s)=v$.

To obtain a local frame near any time $t_0\in I$, project a basis of $N(t_0)$ into $N(t)$; the projected vectors remain independent near $t_0$ and form a smooth frame $f_1(t),\ldots,f_r(t)$, where $r=\dim N(t_0)$. In this frame write $P_{N(t)}\dot f_j(t)=\sum_{i=1}^r C_{ij}(t)f_i(t)$, defining a smooth matrix $C(t)$. Writing $w(t)=\sum_{j=1}^r a_j(t)f_j(t)$ turns the parallel equation into the linear ODE $\dot a(t)+C(t)a(t)=0$ for the coefficient vector $a(t)$. Linear ODE existence and uniqueness gives a unique parallel field through each initial vector on the frame interval. On overlapping intervals, a value at any common time supplies the initial data for continuing the field, and uniqueness makes the two solutions agree on the overlap. The union of intervals containing $s$ with this initial-value property is open in $I$ and closed in $I$: any frame interval around a limit point overlaps the union and extends it to that point. Since $I$ is an interval, the solution extends uniquely to all of $I$.

## Depends on

- [Existence and uniqueness for a globally Lipschitz ODE](../../../../../Analysis/ordinary-differential-equations/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md)

## Sources

- Joel W. Robbin and Dietmar A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), 12 January 2011, §3.1, Theorem 3.3 and its local-frame and patching proof, pp. 134–136; equation (3.3), p. 140; normal-bundle extension of Theorem 3.3, p. 141.
