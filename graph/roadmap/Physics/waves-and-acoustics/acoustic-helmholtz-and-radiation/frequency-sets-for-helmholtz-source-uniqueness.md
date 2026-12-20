# Finite and accumulating frequency sets in the inverse Helmholtz source problem

Fix a single source $f\in C_c^\infty(\mathbb R^3;\mathbb C)$ independent of the wavenumber. For $k>0$ let

$$
u_k(x)=\int_{\mathbb R^3}\frac{e^{ik|x-y|}}{4\pi|x-y|}\,f(y)\,dy,\qquad x\in\mathbb R^3,
$$

be its outgoing Helmholtz field, the convolution of $f$ with the outgoing Green's function $G_k$; it is smooth and solves $(\Delta+k^2)u_k=-f$. Using $\widehat f(\xi)=\int e^{-iy\cdot\xi} f(y)\,dy$, its far-field coefficient is

$$
\lim_{r\to\infty}r e^{-ikr}u_k(r\theta)=\frac{1}{4\pi}\widehat f(k\theta),\qquad |\theta|=1,
$$

uniformly in direction for each fixed $k$. For $S\subset(0,\infty)$, the far-field map at $S$ sends $f$ to these coefficients for all $k\in S$ and all unit $\theta$; it is linear in $f$. The all-direction far fields at $S$ determine $f$ uniquely, that is, the far-field map at $S$ is injective on $C_c^\infty(\mathbb R^3;\mathbb C)$, if $S$ has a finite accumulation point (including zero). For every nonempty finite $S$, by contrast, the far-field map has an infinite-dimensional kernel, even among sources supported in any prescribed open ball. No stability or uniqueness claim for arbitrary discrete unbounded frequency sets is made.

## Depends on

- [Linearized acoustic wave equation, Helmholtz equation and characteristic impedance](linearized-acoustic-helmholtz-equation.md)
- [Outgoing three-dimensional Helmholtz Green's function and Sommerfeld radiation condition](outgoing-helmholtz-greens-function-and-sommerfeld-condition.md)
- [Fourier eq integral](../../../Analysis/harmonic-analysis/fourier-transform/restriction-and-smoothing/fourier-eq-integral.md)

## Proof depends on

- [Fourier inversion formula](../../../Analysis/harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)

## Expansion

A good expansion links:

- A page stating that, for $f\in C_c^\infty(\mathbb R^3;\mathbb C)$, $u_k=G_k*f$ is smooth and solves $(\Delta+k^2)u_k=-f$.
- A page stating that $re^{-ikr}u_k(r\theta)\to\frac1{4\pi}\widehat f(k\theta)$ as $r\to\infty$, uniformly in $|\theta|=1$, for compactly supported $f$.
- A page stating that, for compactly supported integrable $g$ and a unit vector $\theta$, $t\mapsto\widehat g(t\theta)$ extends to an entire function.
- A page stating that $\widehat{(\Delta+k^2)\psi}(\xi)=(k^2-|\xi|^2)\,\widehat\psi(\xi)$ for $\psi\in C_c^\infty(\mathbb R^3;\mathbb C)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=297), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §9.1.5, (9.1.18)–(9.1.23), printed pp. 286–287, for the setting: the Helmholtz equation with Sommerfeld radiation conditions and its oscillatory free-space Green's functions, under sign conventions that differ from the ones fixed here. The main result is derived here.
