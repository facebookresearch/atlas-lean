# Scalar differentiation along a surface curve in chart coordinates

Let $X:U\to\mathbb R^3$ be a smooth regular surface chart with open parameter domain $U\subseteq\mathbb R^2$ and image $V=X(U)$. Fix $q\in U$, put $p=X(q)$, and let $f:V\to\mathbb R$ have smooth coordinate expression $f\circ X$. For $a,b\in\mathbb R$, suppose $\gamma:(-\varepsilon,\varepsilon)\to V$, with $\varepsilon>0$, is a smooth surface curve, meaning that $X^{-1}\circ\gamma$ is smooth, with $\gamma(0)=p$ and ambient velocity $\gamma'(0)=DX(q)(a,b)$. Writing $u,v$ for the first and second parameter coordinates, one has

$$
(f\circ\gamma)'(0)=a\,\partial_u(f\circ X)(q)+b\,\partial_v(f\circ X)(q).
$$

## Depends on

- [Smooth regular surface chart](is-surface-chart.md)

## Proof depends on

None.

## Sources

- A. Petrunin and S. Zamora Barrera, What is differential geometry?: curves and surfaces, arXiv:2012.11814v7 (31 December 2025), §9B, pp. 83–84.
- J. W. Robbin and D. A. Salamon, Introduction to Differential Geometry, ETH Zürich lecture notes, 12 January 2011 version, https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf, §1.2.1, Theorem 1.23(i), pp. 13–14; §1.9.5, Remark 1.143, p. 69, for the chart differential of a real-valued map.
