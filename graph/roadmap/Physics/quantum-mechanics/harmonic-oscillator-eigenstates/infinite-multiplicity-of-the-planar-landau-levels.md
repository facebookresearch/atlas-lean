# Infinite multiplicity of the planar Landau levels

On complex $L^2(\mathbb R^2)$ consider the spinless particle in a nonzero constant magnetic field, without an electric potential. In units of mass, charge magnitude and Planck’s reduced constant equal to one, use the Landau-gauge Hamiltonian

$$H_B=\tfrac12\bigl((-i\partial_x-By)^2+(-i\partial_y)^2\bigr),\qquad B\in\mathbb R\setminus\{0\},$$

with its usual self-adjoint realization on the whole plane. Its spectrum is pure point: the energies are $|B|(n+\tfrac12)$ for $n=0,1,2,\ldots$, and each energy has an infinite-dimensional eigenspace.

Write $\widehat u(\xi,y)=(2\pi)^{-1/2}\int_{\mathbb R}e^{-ix\xi}u(x,y)\,dx$ for the unitary Fourier transform in $x$, and let $h_0,h_1,\ldots$ be the $L^2$-normalized Hermite functions on the line. The eigenspace for $|B|(n+\tfrac12)$ consists exactly of the $u$ with

$$\widehat u(\xi,y)=C(\xi)\,|B|^{1/4}\,h_n\bigl(\sqrt{|B|}\,(y-\xi/B)\bigr),\qquad C\in L^2(\mathbb R),$$

and $u\mapsto C$ is unitary from this eigenspace onto $L^2(\mathbb R)$. Its nonzero elements, the eigenvectors, are those with $C\ne0$. The oscillator state is centred at $y=\xi/B$, which depends on the horizontal frequency $\xi$, while the energy does not.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the state space on the plane and the space of coefficients on the frequency line are complex $L^2$ spaces for Lebesgue measure.

## Proof depends on

- [$L^2$ Fourier transforms as limits of integrals over balls](../../../Analysis/harmonic-analysis/time-frequency-representations/l2-fourier-transforms-as-limits-of-integrals-over-balls.md): apply the unitary angular-frequency Fourier transform in $x$ at fixed $y$. With negative forward phase the horizontal momentum becomes multiplication by $\xi$.
- [Change of variables in the Lebesgue integral on the line](../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md): for fixed $\xi$ translate and rescale by $z=\sqrt{|B|}(y-\xi/B)$. The Jacobian gives a unitary change of variable with the square-root normalization, and the resulting oscillator is independent of $\xi$.
- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): for square-integrable plane states, integrate the squared norm of the vertical section over the horizontal frequency. Its Hermite coefficients are independent functions of $\xi$, not scalar constants.
- [Orthonormality of harmonic oscillator eigenstates](eigenstates-orthonormal-of-one-dim.md): use the one-dimensional Hermite family in $z$. Its normalized states are orthogonal, and the oscillator equation and completeness identify one independent copy of $L^2(\mathbb R_\xi)$ at each energy.

## Informally uses

- [Gauge covariance of the Schrödinger equation](../postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/schrodinger-wave-mechanics/gauge-covariance-of-the-schrodinger-equation.md): Ivrii reaches the Landau gauge from the symmetric gauge by the phase $e^{iBxy/2}$.

## Expansion

Attach the completeness of the one-dimensional Hermite functions in $L^2(\mathbb R)$ (Ivrii, Theorem 4.C.1(iv), pp. 174–175), and the self-adjoint realization of $H_B$ on $L^2(\mathbb R^2)$ together with its unitary equivalence, through the Fourier transform in $x$ and the fiberwise change of variables, to the direct integral over $\xi$ of the scaled one-dimensional oscillator (p. 387).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=397), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.4.2, Example 13.4.3, pp. 384–385, and §13.4.3, Landau levels, p. 387 (the displayed gauge-transformed operator and reduction to the one-dimensional oscillator); for the oscillator see §4.C, Theorem 4.C.1, pp. 174–175.
- Pinned Physlib supplies the [one-dimensional oscillator eigenvalue](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/HarmonicOscillator/OneDimension/TISE.lean#L29) and [eigenfunction equation](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/HarmonicOscillator/OneDimension/TISE.lean#L189-L190), and [density of the Hermite span assuming Plancherel](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/HarmonicOscillator/OneDimension/Completeness.lean#L446-L450). These are inputs for the fibers, not a formalization of the planar magnetic spectrum.
