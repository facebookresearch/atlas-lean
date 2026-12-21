# Curve length in surface coordinates

Let $X:U\to\mathbb R^3$ be a smooth regular surface chart on an open set $U\subseteq\mathbb R^2$. Let $a\le b$ be real numbers and let $q:[a,b]\to U$ be a $C^1$ path. For a Euclidean path $\gamma$ on $[a,b]$ with $a<b$, its arc length $L(\gamma)$ is the supremum of the sums $\sum_{i=1}^n\|\gamma(t_i)-\gamma(t_{i-1})\|$ over finite partitions $a=t_0<\cdots<t_n=b$ with $n\ge1$, using the Euclidean norm. For $a=b$, set $L(\gamma)=0$. With $g_X(p)=DX(p)^T DX(p)$ and $T$ denoting transpose, one has

$$
L(X\circ q)=\int_a^b \sqrt{q'(t)^Tg_X(q(t))q'(t)}\,dt.
$$

When $a=b$, the integral is understood to be zero without evaluating the integrand.

## Depends on

- [Smooth regular surface chart](is-surface-chart.md)

## Proof depends on

- [Squared speed in surface coordinates](surface-chart-squared-speed.md)
- [Length of a $C^1$ curve](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Sources

- J. W. Robbin and D. A. Salamon, "Introduction to Differential Geometry", ETH Zürich lecture notes, 12 January 2011 version, §2.1, derivation of equation (2.6), p. 86, https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=94.
