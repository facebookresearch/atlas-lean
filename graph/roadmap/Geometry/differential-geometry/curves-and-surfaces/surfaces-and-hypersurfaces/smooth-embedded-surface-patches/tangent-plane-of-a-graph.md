# Affine tangent plane of a smooth graph

Let $U\subseteq\mathbb R^2$ be open, let $h:U\to\mathbb R$ be smooth, and let $q\in U$. Set $S=\{(x,h(x)):x\in U\}\subseteq\mathbb R^2\times\mathbb R$ and $p=(q,h(q))$. The affine tangent plane of $S$ at $p$ is the translate by $p$ of the graph of the derivative $Dh(q):\mathbb R^2\to\mathbb R$:

$$
p+\{(v,Dh(q)v):v\in\mathbb R^2\}.
$$

## Depends on

- [Affine tangent plane](affine-tangent-plane.md)

## Proof depends on

- [Smooth regular surface chart](is-surface-chart.md)
- [Tangent vectors of a surface](tangent-vectors.md): differentiating a curve in the graph gives $(v,Dh(q)v)$, and the graph over $q+tv$ realizes each such vector.

## Sources

- J. W. Robbin and D. A. Salamon, Introduction to Differential Geometry, ETH Zürich lecture notes, 12 January 2011 version, https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf, §1.1.3, Example 1.6, p. 5; §1.2.1, Theorem 1.23(i), pp. 13–14.
