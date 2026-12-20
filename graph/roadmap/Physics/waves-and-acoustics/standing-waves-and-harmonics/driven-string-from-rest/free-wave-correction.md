# Free-wave correction for a driven string starting from rest

Let $L>0$ and $a>0$ be the length and wave speed of a fixed-end string, and let $F_0\in\mathbb R$ and $\omega>0$. Suppose $p$ is a particular displacement for the spatially uniform drive $F_0\cos(\omega t)$: it vanishes at both ends and satisfies

$$p_{tt}=a^2p_{xx}+F_0\cos(\omega t)\qquad (0<x<L,\ t>0).$$

Suppose $w$ solves the free equation $w_{tt}=a^2w_{xx}$ with the same zero endpoint values and with initial data

$$w(x,0)=-p(x,0),\qquad w_t(x,0)=-p_t(x,0)\qquad (0<x<L).$$

Then $y=p+w$ solves the forced equation with both ends fixed and with $y(x,0)=y_t(x,0)=0$. The particular displacement need not itself start from rest. This construction is conditional on having the two component solutions and their indicated initial traces.

## Depends on

- [Fixed-end string problem with prescribed displacement and velocity](../fixed-end-string-problem.md)
- [A real function of t and x as a one-component vector field](../../travelling-wave-solutions-of-the-wave-equation/scalar-wave-field.md): the scalar field is the transverse displacement, written here with position first.
- [Partial derivative along a coordinate axis](../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md): differentiate in time at fixed position and in position at fixed time.
- [Angular frequency ω = 2πν of a frequency ν](../../frequency-wavenumber-and-wavelength/angular-frequency.md)

## Proof depends on

- [Jacobian of a linear map given by a matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-fun-mul-vec.md) and [Chain rule for Jacobian matrices](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): on each coordinate slice, addition has derivative $(1,1)$, so the first and second derivatives of the sum add. The endpoint values add and the two initial traces cancel.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §5.3.1, (5.6)–(5.7), p. 286, and (5.8) and the free-wave correction in the following paragraph, p. 287. Verification of the sum against the forced equation and side conditions is posed as an exercise in Exercise 5.3.1, p. 287.
