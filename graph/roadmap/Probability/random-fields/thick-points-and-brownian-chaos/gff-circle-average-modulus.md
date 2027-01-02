# Small-scale modulus of GFF circle averages

Let $D$ be a bounded simply connected planar domain with smooth boundary. Let $F_r(z)$ be the circle average of the zero-boundary Gaussian free field in the normalization $F=h/\sqrt{2\pi}$, where $h$ has unit logarithmic variance coefficient.

There is a modification $\widetilde F$ of the circle-average process with the following property. For each $0<\eta<1/2$ and $\delta,\zeta>0$ there is an almost surely finite random constant $M$ such that almost surely

$$
|\widetilde F_r(z)-\widetilde F_s(w)|
\le M\bigl(\log(1/r)\bigr)^\zeta
\frac{\|(z,r)-(w,s)\|_2^\eta}{r^{\eta+\delta}}
$$

simultaneously for $z,w\in D$ and $0<r,s\le 1/2$ with $1/2\le r/s\le 2$, $r<\operatorname{dist}(z,\partial D)$ and $s<\operatorname{dist}(w,\partial D)$. The norm is Euclidean on $\mathbb R^2\times\mathbb R$.

## Depends on

- [Circle averages of the planar GFF](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md)

## Proof depends on

- [Moments of increments of GFF circle averages](gff-circle-average-increment-moments.md)

## Expansion

Link the scale-dependent Kolmogorov–Chentsov argument for comparable radii, including the choice of a single modification. Work only with the small radii in the statement.

## Sources

- X. Hu, J. Miller and Y. Peres, *Thick points of the Gaussian free field*, Ann. Probab. 38 (2010), [arXiv:0902.3842v3](https://arxiv.org/abs/0902.3842v3), §2, Proposition 2.1, (2.4), pp. 9–10, restricted here to radii at most $1/2$; §3.1, p. 12, for the small-scale application.
