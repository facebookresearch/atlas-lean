# Sine-series displacement of a hinged beam released from rest

Consider the hinged unit beam with $a>0$, initial deflection $f$ and zero initial velocity. Suppose the sine series of the initial deflection represents it at every interior point:

$$f(x)=\sum_{n=1}^{\infty}b_n\sin(n\pi x)\qquad(0<x<1).$$

The sine-series representation of the transverse displacement is

$$y(x,t)=\sum_{n=1}^{\infty}b_n\sin(n\pi x)\cos\!\bigl(a^2 n^2\pi^2 t\bigr).$$

Here the natural angular frequencies are the square multiples $n^2$ of the fundamental angular frequency $a^2\pi^2$.

## Depends on

- [Hinged unit beam released from rest](hinged-unit-beam-released-from-rest.md)
- [Simply supported beam mode](../beam-modes-simply-supported-mode-and-clamped-fre/beam-mode.md)
- [Modal frequency of a simply supported beam](../beam-modes-simply-supported-mode-and-clamped-fre/beam-freq.md)
- [Convergence of a series in order](../../../../Analysis/sequences-and-series/convergence/riemann-rearrangement-theorem/ordered-has-sum.md): the modes are summed in increasing order of $n$.

## Proof depends on

- [Spatial eigenvalues and eigenfunctions of a hinged unit beam](hinged-spatial-eigenpairs.md): separation supplies the spatial shapes and the constants in the temporal equations.
- [Simply supported modes solve the beam equation](../beam-modes-simply-supported-mode-and-clamped-fre/beam-mode-beam-equation.md): each finite partial sum is built from separated solutions with temporal cosine factors.

## Expansion

Justify the infinite superposition of the separated solutions used in Lebl, §5.2, pp. 283–284, distinguishing convergence of the displacement series from differentiation of that series.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §5.2, equation (5.5), p. 282, the sine expansion and temporal factors on p. 283, and the initial displacement and frequency discussion on p. 284.
