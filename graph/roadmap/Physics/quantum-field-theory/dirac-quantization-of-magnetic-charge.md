# Dirac quantization of magnetic charge

Let $e,g\in\mathbb R$, $m>0$ and $\hbar>0$. On $X=\mathbb R^3\setminus\{0\}$ take the magnetic field $B=g\hat r/r^2$, where $r$ is distance from the origin and $\hat r$ the outward radial unit vector. Its outward flux is $G=4\pi g$. Use the coupling $p-eA$ in the Hamiltonian $(p-eA)^2/(2m)$ with $p=-i\hbar\nabla$.

For the north and south potentials with flux $G$, the wave functions are related by the local gauge change

$$
\psi_N=\exp\!\left(\frac{2ieg\varphi}{\hbar}\right)\psi_S,
$$

where $\varphi$ is a local azimuth on the overlap. The multiplier defines a smooth single-valued transition function on the whole overlap if and only if

$$
\frac{eG}{2\pi\hbar}=\frac{2eg}{\hbar}\in\mathbb Z.
$$

## Depends on

- [North and south potentials for a magnetic monopole](north-and-south-monopole-potentials.md)
- [Lagrangian and Hamiltonian of a charged particle in an electromagnetic field](../classical-mechanics/hamiltonian-and-lagrangian-mechanics/charged-particle-in-an-electromagnetic-field.md), for the minimal coupling convention

## Proof depends on

- [Gauge covariance of the Schrödinger equation](../quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/schrodinger-wave-mechanics/gauge-covariance-of-the-schrodinger-equation.md), applied on a domain with a smooth azimuth
- [Single-valued phase on the monopole overlap](single-valued-phase-on-the-monopole-overlap.md)

## Related results

- For $g\ne 0$, no smooth vector field $A$ on all of $X$ satisfies $\nabla\times A=B$. See [Fields obeying the homogeneous Maxwell equations on all of space and time have potentials](../fields-electromagnetism/electromagnetic-radiation-foundations/potentials-from-the-homogeneous-maxwell-equations.md), the punctured-space example in the last paragraph before **Depends on**.

## Expansion

Separate the following tasks from single-valuedness of the phase:

- Express the allowed charges for fixed $g\ne0$ as multiples of $\hbar/(2g)$. Check the change to $eg=n\hbar c/2$ for $n\in\mathbb Z$ when the coupling is $p-eA/c$, with $c>0$ the speed of light.
- For the flux two-form $F_B$ of $B$, the equivalence between $eG/\hbar\in2\pi\mathbb Z$ and the existence of a Hermitian line bundle over $X$ with a unitary connection of curvature $F=-i(e/\hbar)F_B$. The first Chern number of such a bundle on every outward-oriented sphere $S$ centered at the origin is $\frac{i}{2\pi}\int_S F=2eg/\hbar$ (Tong, §1.1.2, discussion following (1.8), with $G=4\pi g$).

## Sources

- D. Tong, [*Gauge Theory*](https://www.damtp.cam.ac.uk/user/tong/gaugetheory/gt.pdf), University of Cambridge lecture notes (2018), §1.1, (1.1), §1.1.1, (1.3), and §1.1.2, (1.8) and the following wave function and Chern number discussion. The notes use the total flux as the magnetic charge. The smooth overlap criterion is derived here. The bundle equivalence is a separate target.
- P. A. M. Dirac, *Quantised singularities in the electromagnetic field*, Proceedings of the Royal Society of London A 133 (1931), [60–72](https://doi.org/10.1098/rspa.1931.0130) (not read; unverified).
- T. T. Wu and C. N. Yang, *Concept of nonintegrable phase factors and global formulation of gauge fields*, Physical Review D 12 (1975), [3845–3857](https://doi.org/10.1103/PhysRevD.12.3845) (not read; unverified).
- Susskind, L. and Friedman, A., *Special Relativity and Classical Field Theory: The Theoretical Minimum*, Basic Books, New York, 2017, ISBN 978-0-465-09334-2, Appendix A (not read; unverified).
