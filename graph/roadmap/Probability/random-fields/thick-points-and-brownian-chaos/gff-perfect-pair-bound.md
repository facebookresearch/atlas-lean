# Two-point estimate for perfect GFF points

Let $D$ be a bounded simply connected planar domain with smooth boundary containing the closed unit disk about every point of $H=[0,1]^2$. For fixed $0<a\le 2$ write $E^n(z)$ for the event that $z$ is $n$-perfect for the zero-boundary Gaussian free field on $D$, using the circle-average increments with unit logarithmic variance coefficient. For integers $\ell\ge 1$ set

$$
s_\ell=1/\ell!,\qquad g_\ell=\prod_{k=1}^\ell\exp\!\left(\tfrac12\sqrt{\log k}\right).
$$

Write $S(z,s)$ for the closed axis-parallel square centered at $z$ of side $s$. There is a constant $C>0$ such that for all $z,w\in H$, integers $\ell\ge 1$ with $w\in S(z,s_\ell)\setminus S(z,s_{\ell+1})$, and integers $n\ge\ell$,

$$
\mathbb P(E^n(z)\cap E^n(w))
\le C^\ell g_\ell^{-a}s_\ell^{-a}\,\mathbb P(E^n(z))\,\mathbb P(E^n(w)).
$$

## Depends on

- [Perfect thick points on factorial grids](gff-perfect-thick-points.md)

## Proof depends on

- [Circle averages of the planar GFF](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md)
- [Independent circle-average increments on disjoint annuli](gff-disjoint-annulus-increments.md)
- [Brownian motion in a tube around a line](brownian-tube-lower-bound.md)

## Expansion

Link the independence of the two retained families of increments after omitting scales near the separation of the centers. Account for the probability cost of the omitted scales and the uniform lower bound for the tail event $F_{n+1}$.

## Sources

- X. Hu, J. Miller and Y. Peres, *Thick points of the Gaussian free field*, Ann. Probab. 38 (2010), [arXiv:0902.3842v3](https://arxiv.org/abs/0902.3842v3), §3.2, pp. 14–15, product immediately before Lemma 3.3 and Lemma 3.3 with proof ($g_\ell$ is their $\gamma_\ell$).
