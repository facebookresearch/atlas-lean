# Squared speed in surface coordinates

Let $X:U\to\mathbb R^3$ be a smooth regular surface chart on an open set $U\subseteq\mathbb R^2$ with coordinates $(u,v)$. At $p\in U$, let $E=X_u(p)\cdot X_u(p)$, $F=X_u(p)\cdot X_v(p)$, and $G=X_v(p)\cdot X_v(p)$, where the dot denotes the Euclidean inner product. Write $g_X(p)=DX(p)^T DX(p)$, with $T$ denoting transpose. For every column vector $w=(a,b)^T\in\mathbb R^2$, the squared Euclidean norm of its image under the derivative is

$$
\|DX(p)w\|^2=w^Tg_X(p)w=Ea^2+2Fab+Gb^2.
$$

## Depends on

- [Smooth regular surface chart](is-surface-chart.md)
- [First partial derivative of a surface chart](chart-partial-u.md)
- [Second partial derivative of a surface chart](chart-partial-v.md)

## Proof depends on

None.

## Sources

- J. W. Robbin and D. A. Salamon, "Introduction to Differential Geometry", ETH Zürich lecture notes, 12 January 2011 version, §2.1, derivation of (2.6) using (2.5), p. 86, https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=94.
