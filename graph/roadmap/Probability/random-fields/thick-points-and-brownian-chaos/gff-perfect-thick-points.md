# Perfect thick points on factorial grids

Let $D$ be a bounded simply connected planar domain with smooth boundary containing the closed unit disk about every point of $H=[0,1]^2$. For the zero-boundary Gaussian free field $h$ on $D$ with unit logarithmic variance coefficient, use jointly continuous circle averages and write $B(z,t)=h_{e^{-t}}(z)$ for $z\in H$, $t\ge 0$.

Fix $0<a\le 2$. For integers $m\ge 1$ put $s_m=1/m!$ and $t_m=\log(m!)$. The event $E_m(z)$ requires

$$
\left|B(z,t)-B(z,t_m)-\sqrt{2a}(t-t_m)\right|
\le\sqrt{t_{m+1}-t_m}\qquad(t_m<t\le t_{m+1}).
$$

The event $F_m(z)$ controls all later times:

$$
|B(z,t)-B(z,t_m)|\le (t-t_m)+1\qquad\text{for every }t\ge t_m.
$$

For an integer $n\ge 1$, call $z$ **$n$-perfect** on the event

$$
E^n(z)=\left(\bigcap_{m=1}^n E_m(z)\right)\cap F_{n+1}(z).
$$

Write $S(z,s)$ for the closed axis-parallel square of center $z$ and side $s$. Subdivide $H$ into $(n!)^2$ squares of side $s_n$; let $C_n$ be their centers and $C_n(a)$ the $n$-perfect centers among them. The **perfect thick points** form the random set

$$
P(a)=\bigcap_{k\ge 1}\overline{\bigcup_{n\ge k}\ \bigcup_{z\in C_n(a)} S(z,s_n)}.
$$

The closure is taken after the union over all levels $n\ge k$.

## Depends on

- [Circle averages of the planar GFF](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md)

## Proof depends on

None.

## Sources

- X. Hu, J. Miller and Y. Peres, *Thick points of the Gaussian free field*, Ann. Probab. 38 (2010), [arXiv:0902.3842v3](https://arxiv.org/abs/0902.3842v3), §2, p. 8, definition of $B$; §3.2, pp. 13–14, definitions before Lemma 3.2. The bound defining $F_m$ is read pointwise in $t$, as used for $t\ge t_{n+1}$ on p. 14.
