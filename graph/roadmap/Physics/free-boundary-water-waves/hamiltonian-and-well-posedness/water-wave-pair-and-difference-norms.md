# Sobolev norms for water-wave states and their differences

Let $d\ge 1$ be an integer, $T>0$ and $r\ge 0$. Write $H^a=H^a(\mathbb R^d)$ for the inhomogeneous Sobolev space of order $a$, with real-valued functions here. For a pair $u=(u_1,u_2)$ in $L^\infty(0,T;H^{r+1/2}\times H^r)$, set

$$
\|u\|_{X^r(T)}=\operatorname*{ess\,sup}_{0<t<T}
\|(u_1(t),u_2(t))\|_{H^{r+1/2}\times H^r}.
$$

The essential supremum uses Lebesgue measure in time and the norm on the right is the Sobolev product norm.

For $s>2+d/2$ and two continuous pairs $(\eta_j,\psi_j):[0,T]\to H^{s+1/2}\times H^s$, $j=1,2$, the comparison notation is

$$
M_j=\|(\eta_j,\psi_j)\|_{X^s(T)},\qquad
N=\|(\eta_1-\eta_2,\psi_1-\psi_2)\|_{X^{s-3/2}(T)}.
$$

Thus the two components in the definition of $N$ have orders $s-1$ and $s-3/2$, respectively.

## Depends on

- [The Fourier Sobolev space $H^s(\mathbb R^n)$](../../../Analysis/function-spaces/fourier-sobolev-spaces/sobolev-space-of-real-order.md), for the spatial spaces.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), with $p=\infty$ and values in the product space.
- [Essential supremum of a function](../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md), for the time norm.
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md), restricted to $(0,T)$.

## Proof depends on

This is notation for norms.

## Sources

- T. Alazard, N. Burq and C. Zuily, [*On the Water Waves Equations with Surface Tension*](https://arxiv.org/pdf/0906.4406v1#page=41), [arXiv:0906.4406v1](https://arxiv.org/abs/0906.4406v1), §5.6, (5.19), p. 41, for $X^r(T)$; §6.2, Lemma 6.5, p. 44, for $M_j$ and $N$.
- Journal edition: T. Alazard, N. Burq and C. Zuily, *On the water-wave equations with surface tension*, *Duke Mathematical Journal* 158 (2011), no. 3, 413–499 (not read; unverified).
