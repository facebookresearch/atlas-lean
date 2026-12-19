# Absolute convergence of the cold-end heat series

**Lemma (interval form of Kinnunen’s §2.12, Steps 3–4).** Let $L>0$, let $a^2>0$ be the thermal diffusivity, and let $g\in L^2(0,L)$ be real-valued, with Lebesgue measure on $(0,L)$. For each integer $j\ge 1$, put $k_j=j\pi/L$ and

$$
b_j=\frac{2}{L}\int_0^L g(y)\sin(k_jy)\,dy.
$$

For each fixed $t>0$ and every $x\in[0,L]$, the terms of the cold-end sine series satisfy

$$
\left|b_j e^{-a^2k_j^2t}\sin(k_jx)\right|
\le \frac{2}{L}\|g\|_{L^1(0,L)}e^{-a^2k_j^2t}.
$$

The right-hand side is summable over $j$ and independent of $x$, so the series of absolute values converges uniformly on $[0,L]$.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Sources

- Juha Kinnunen, *Partial Differential Equations* (Aalto University, 2025), [§2.12, Steps 3–4, pp. 50–51](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=53), for the bounded-coefficient estimate and Gaussian majorant; [§2.12, Theorem 2.66, p. 53](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=56), for their application to the interval sine series.
