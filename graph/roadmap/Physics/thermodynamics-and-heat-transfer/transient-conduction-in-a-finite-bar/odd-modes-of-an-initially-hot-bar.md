# Odd modes of an initially hot bar

A uniform bar of length $\pi$ has no internal source and is insulated along its sides. Its interior is initially at $100$ degrees, both ends are held at zero for $t>0$, and the thermal diffusivity is one. The resulting temperature is

$$
u(x,t)=\frac{400}{\pi}\sum_{m=0}^{\infty}
\frac{e^{-(2m+1)^2t}}{2m+1}\sin((2m+1)x),\qquad 0\le x\le\pi,\quad t>0.
$$

Only the odd spatial modes occur. The initial profile is the constant $100$ in $L^2(0,\pi)$; the positive-time end temperatures do not prescribe compatible initial values at the two corners.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sine basis functions on $[0, 1]$](../../../Analysis/ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-basis-fun.md)

## Proof sketch

The sine coefficient of index $j\ge1$ is $\frac{2}{\pi}\int_0^\pi 100\sin(jx)\,dx=\frac{200}{j\pi}(1-\cos(j\pi))$. It is zero for even $j$ and $400/(j\pi)$ for odd $j$. The time factor of each surviving mode is $e^{-j^2t}$, since it is the second spatial derivative, not the first, that enters the heat equation.

## Proof depends on

- [Sine series for a bar with cold ends](sine-series-for-a-bar-with-cold-ends.md): substitute the constant initial profile, the given length and unit diffusivity.

## Sources

- Juha Kinnunen, *Partial Differential Equations* (Aalto University, 2025), [§2.12, Example 2.67, p. 54](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=57); [Theorem 2.66 and the boundary conditions, p. 53](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=56).
