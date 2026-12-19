# Fixed-end string with linearly increasing initial velocity

A string of length one and wave speed one has fixed ends, zero initial displacement and initial velocity $h(x)=x$ for $0<x<1$. Let $\widetilde h$ be the odd $2$-periodic extension, so $\widetilde h(s)=s$ on $(-1,1)$; take its values at odd integers to be zero. Define $H$ on the whole line by

$$
 H(s)=\tfrac12(s^2-1)\quad(-1\le s\le1),\qquad H(s+2)=H(s).
$$

The two endpoint values agree, so $H$ is continuous across the joins. For $0\le x\le1$ and $t\ge0$, the reflected d’Alembert profile is

$$
 u(x,t)=\tfrac12\int_{x-t}^{x+t}\widetilde h(s)\,ds
       =\tfrac12\bigl(H(x+t)-H(x-t)\bigr).
$$

The quadratic on $[-1,1]$ can be used at both arguments when $0<x<1$ and $0<t<1-x$. There it gives $u(x,t)=xt$. At other times one uses the periodic $H$ at each argument, not a periodic extension of the polynomial $xt$.

The left limit of the initial velocity at $1$ is $1$, whereas a smooth displacement with a fixed right endpoint would have zero velocity there. Changing the velocity at a single endpoint does not change the integral. The formula does not assert classical twice differentiability across the reflected jumps.

## Depends on

- [Fixed-end string problem with prescribed displacement and velocity](fixed-end-string-problem.md)
- [Odd periodic extension of fixed-end string data](odd-periodic-extension-of-fixed-end-data.md): apply the odd reflection to the interior velocity and set the endpoint samples to zero; the resulting velocity need not be continuous.
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): integrate the reflected velocity on each interval between joins. The quadratic pieces of its primitive meet continuously, so intermediate endpoint values cancel.

## Related topics

- [Normal modes of a string with fixed ends](normal-modes-of-a-string-with-fixed-ends.md): the classical reflected-wave theorem assumes compatible endpoint velocities. The integral here remains meaningful without that smoothness hypothesis.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§6.2, Example 6.7, p. 172](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=175) (initial velocity, primitive and displacement integral); [Remark 6.5(7), p. 171](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=174) (the formula for nonsmooth data need not give a classical solution).
