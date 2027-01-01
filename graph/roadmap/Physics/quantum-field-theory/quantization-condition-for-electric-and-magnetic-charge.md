# Dirac quantization condition for electric and magnetic charge

Let $e,g\in\mathbb R$ and $\hbar>0$, and put $G=4\pi g$. Let $V=\{(x,y,z)\in\mathbb R^3:x^2+y^2>0\}$, the overlap of the domains of the north and south potentials of the monopole field $B=g\hat r/r^2$, which has the outward flux $G$. The multiplier $\exp(2ieg\varphi/\hbar)$ of the [gauge change between these potentials](wave-functions-in-the-two-monopole-gauges.md) is given locally by an azimuth: an azimuth of $p=(x,y,z)\in V$ is any real number $\varphi$ with

$$
\exp(i\varphi)=\frac{x+iy}{\sqrt{x^2+y^2}} .
$$

Let $U(1)=\{w\in\mathbb C:|w|=1\}$ be the unit circle. The following are equivalent:

1. The multiplier is a smooth single-valued transition function on the whole overlap: there is a smooth map $T\colon V\to U(1)$ with $T(p)=\exp(2ieg\varphi/\hbar)$ for every $p\in V$ and every azimuth $\varphi$ of $p$.
2. The number $eG/(2\pi\hbar)=2eg/\hbar$ is an integer.

For $g\ne0$ the electric charges $e$ allowed by this condition are the integer multiples of $\hbar/(2g)$. For $g=0$ the condition holds for every $e$.

If the coupling in the Hamiltonian is $p-eA/c$ with $c>0$ the speed of light, then the multiplier is $\exp(2ieg\varphi/(\hbar c))$, and it is single-valued in the sense of 1 if and only if $eg=n\hbar c/2$ for some $n\in\mathbb Z$.

## Depends on

- [Wave functions in the north and south monopole gauges](wave-functions-in-the-two-monopole-gauges.md), for the multiplier
- [Complex exponential in real coordinates](../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md), for the definition of an azimuth

## Proof depends on

- [Single-valued phase on the monopole overlap](single-valued-phase-on-the-monopole-overlap.md)

## Expansion

First compare the condition with the cited notes, whose magnetic charge is the flux $G$. The equivalence is the linked criterion for the exponent $2eg/\hbar$; the other two claims follow from it by dividing by $2g/\hbar$ and by replacing $e$ with $e/c$.

## Related results

- [A Hermitian line bundle with the curvature of a magnetic monopole](line-bundles-with-monopole-curvature.md), for the same condition as the existence of a line bundle with connection
- For $g\ne 0$, no smooth vector field $A$ on all of $\mathbb R^3\setminus\{0\}$ satisfies $\nabla\times A=B$. See [Fields obeying the homogeneous Maxwell equations on all of space and time have potentials](../fields-electromagnetism/electromagnetic-radiation-foundations/potentials-from-the-homogeneous-maxwell-equations.md), the punctured-space example in the last paragraph before **Depends on**.

## Sources

- D. Tong, [*Gauge Theory*](https://www.damtp.cam.ac.uk/user/tong/gaugetheory/gt.pdf), University of Cambridge lecture notes (2018), §1.1, (1.1), §1.1.1, (1.3), and §1.1.2, (1.8) and the following wave function discussion. The notes use the total flux as the magnetic charge. The smooth overlap criterion is derived here.
- P. A. M. Dirac, *Quantised singularities in the electromagnetic field*, Proceedings of the Royal Society of London A 133 (1931), [60–72](https://doi.org/10.1098/rspa.1931.0130) (not read; unverified).
- Susskind, L. and Friedman, A., *Special Relativity and Classical Field Theory: The Theoretical Minimum*, Basic Books, New York, 2017, ISBN 978-0-465-09334-2, Appendix A (not read; unverified).
