# Circumradius of a simplex from its edge lengths

Let $n \ge 1$ and let $p_0, \dots, p_n \in \mathbb{R}^n$ be affinely independent. Let $R$ be the radius of the unique sphere in $\mathbb{R}^n$ through $p_0, \dots, p_n$, let $D = (d_{ij}^2)_{0 \le i, j \le n}$ be the $(n + 1) \times (n + 1)$ matrix of squared distances $d_{ij} = \lVert p_i - p_j \rVert$, and let $\operatorname{CM}(p_0, \dots, p_n)$ be the Cayley–Menger determinant, the determinant of $D$ bordered by a first row and a first column $(0, 1, \dots, 1)$. Then $\operatorname{CM}(p_0, \dots, p_n) \ne 0$ and

$$
R^2 = -\,\frac{\det D}{2\, \operatorname{CM}(p_0, \dots, p_n)} .
$$

For $n = 1$ this gives $R = d_{01}/2$, and for $n = 2$ it gives the circumradius $R = abc/(4K)$ of a triangle with sides $a, b, c$ and area $K$.

The $n + 1$ vertices and the circumcenter are $n + 2$ points of $\mathbb{R}^n$, so their Cayley–Menger determinant vanishes; expanding it by the Schur complement of the invertible bordered matrix gives the formula.

## Depends on

None. The Cayley–Menger determinant and the matrix $D$ are defined in the statement.

## Proof depends on

- [Cayley–Menger formula for the volume of a simplex](cayley-menger-volume-formula.md): the nonvanishing of the Cayley–Menger determinant of affinely independent points, and the vanishing of that of $n + 2$ points in $\mathbb{R}^n$.

## Sources

- F. Vallentin, [*Problem Sheet 3: Application to lattice sphere coverings*](https://www.epfl.ch/labs/tn/wp-content/uploads/2020/08/Exercises-Frank-3.pdf), lecture exercises for the Online Summer School on Optimization, Interpolation and Modular Forms, August 2020, Problem 3.1: part (a) states the vanishing for $n+2$ points in $\mathbb{R}^n$; part (b) states exactly $R^2=-\det D/(2\operatorname{CM})$ for an $n$-dimensional simplex, with the bordered determinant defined there.
- I. Pak, [*Lectures on Discrete and Polyhedral Geometry*](https://www.math.ucla.edu/~pak/geompol8.pdf), Theorem 34.5, for $\operatorname{CM}=(-1)^{n+1}2^n(n!)^2\operatorname{vol}^2$ and hence its nonvanishing for affinely independent vertices.
