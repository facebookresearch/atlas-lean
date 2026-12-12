# Finite and accumulating frequency sets in the inverse Helmholtz source problem

Fix a single source $f\in C_c^\infty(\mathbb R^3;\mathbb C)$ independent of the wavenumber. For $k>0$ let $u_k$ be its outgoing Helmholtz field with the sign convention $(\Delta+k^2)u_k=-f$ and outgoing phase $e^{ik|x|}$. Using $\widehat f(\xi)=\int e^{-iy\cdot\xi} f(y)\,dy$, its far-field coefficient is

$$
\lim_{r\to\infty}r e^{-ikr}u_k(r\theta)=\frac{1}{4\pi}\widehat f(k\theta),\qquad |\theta|=1,
$$

uniformly in direction for each fixed $k$. The all-direction far fields at a set $S\subset(0,\infty)$ determine $f$ uniquely if $S$ has a finite accumulation point (including zero). For every nonempty finite $S$, by contrast, the far-field map has an infinite-dimensional kernel, even among sources supported in any prescribed open ball. No stability or uniqueness claim for arbitrary discrete unbounded frequency sets is made.

## Depends on

- [Linearized acoustic wave equation, Helmholtz equation and characteristic impedance](linearized-acoustic-helmholtz-equation.md): the stationary problem here uses $-f$ on the right. The same spatial source is tested at every $k$; allowing it to change with frequency would change the question.
- [Fourier eq integral](../../../Analysis/harmonic-analysis/fourier-transform/restriction-and-smoothing/fourier-eq-integral.md): the angular forward transform has no prefactor, so the factor $1/(4\pi)$ comes only from the three-dimensional Green kernel.

## Proof depends on

- [Outgoing three-dimensional Helmholtz Green's function and Sommerfeld radiation condition](outgoing-helmholtz-greens-function-and-sommerfeld-condition.md): convolve $f$ with $e^{ik|x-y|}/(4\pi|x-y|)$. For $y$ in the fixed compact support and $|\theta|=1$, $|r\theta-y|=r-\theta\cdot y+O(1/r)$ and $r/|r\theta-y|=1+O(1/r)$ uniformly as $r\to\infty$. Thus the scaled field differs from the stated Fourier integral by at most $C(k,\operatorname{supp}f)\|f\|_1/r$. To see the finite-frequency obstruction, take $S=\{k_1,\ldots,k_m\}$ and apply $\prod_j(\Delta+k_j^2)$ to an arbitrary smooth test function supported in the chosen ball. Its Fourier transform is the transform of the test function times $\prod_j(k_j^2-|\xi|^2)$, by integration by parts. This vanishes on all measured spheres. The differential operator is injective on tests: a zero output forces the continuous Fourier transform to vanish off the finitely many spheres and hence everywhere. Its image is therefore infinite dimensional.
- [Fourier inversion formula](../../../Analysis/harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md): for accumulating frequencies apply the formula to the difference of two sources with the same data. For each unit $\theta$ the function $F_\theta(z)=\int e^{-iz\theta\cdot y}f(y)\,dy$ is entire, by the exponential series uniformly on bounded $z$ and on the compact support. Its zeros include $S$. A nonzero entire function has isolated zeros, as its first nonzero Taylor term factors off a finite power at any zero. Thus $F_\theta$ vanishes identically. Every real frequency is covered by these lines, so Fourier inversion gives $f=0$. Inversion is applicable to the compactly supported smooth difference and its rapidly decreasing transform; rescaling frequency converts the cycles convention of the linked result to this angular convention.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=297), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §9.1.5, (9.1.18)–(9.1.23), printed pp. 286–287. Ivrii gives the oscillatory free-space kernels and distinguishes their signs. Here the $e^{ik|x|}$ phase and right side $-f$ fix the sign explicitly. The uniform far-field coefficient and the finite versus accumulating frequency conclusions are deductions for compactly supported smooth sources.
