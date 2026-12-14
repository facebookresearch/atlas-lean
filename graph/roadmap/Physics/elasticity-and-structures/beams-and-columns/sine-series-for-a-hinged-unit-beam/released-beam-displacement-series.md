# Sine-series displacement of a hinged beam released from rest

Consider the hinged unit beam with $a>0$, initial deflection $f$ and zero initial velocity, and suppose that

$$f(x)=\sum_{n=1}^{\infty}b_n\sin(n\pi x)\qquad(0<x<1).$$

For each $n\ge1$, the separated function $y_n(x,t)=\sin(n\pi x)\cos(a^2n^2\pi^2t)$ satisfies $y_{tt}+a^4y_{xxxx}=0$, both hinged end conditions and $\partial_t y_n(x,0)=0$; hence so does every finite sum $\sum_{n\le N}b_ny_n$. At $t=0$ the separated series

$$\sum_{n=1}^{\infty}b_n\sin(n\pi x)\cos\!\bigl(a^2n^2\pi^2t\bigr)$$

equals $f(x)$ for $0<x<1$. The angular frequencies $a^2n^2\pi^2$ are the square multiples $n^2$ of $a^2\pi^2$.

## Depends on

- [Hinged unit beam released from rest](hinged-unit-beam-released-from-rest.md)
- [Simply supported beam mode](../beam-modes-simply-supported-mode-and-clamped-fre/beam-mode.md)
- [Modal frequency of a simply supported beam](../beam-modes-simply-supported-mode-and-clamped-fre/beam-freq.md)
- [Convergence of a series in order](../../../../Analysis/sequences-and-series/convergence/riemann-rearrangement-theorem/ordered-has-sum.md): the modes are summed in increasing order of $n$.

## Proof depends on

- [Spatial eigenvalues and eigenfunctions of a hinged unit beam](hinged-spatial-eigenpairs.md): separation supplies the spatial shapes and the constants in the temporal equations.
- [Temporal factors of a hinged unit beam released from rest](hinged-temporal-factors.md): the temporal cosine factors with $T_n(0)=1$ and $T_n'(0)=0$ supply the evaluation at $t=0$ and zero initial velocity.
- [Simply supported modes solve the beam equation](../beam-modes-simply-supported-mode-and-clamped-fre/beam-mode-beam-equation.md): each finite partial sum is built from separated solutions with temporal cosine factors.
- [A beam mode vanishes at the left support](../beam-modes-simply-supported-mode-and-clamped-fre/beam-mode-zero-left.md)
- [A beam mode vanishes at the right support](../beam-modes-simply-supported-mode-and-clamped-fre/beam-mode-zero-right.md)
- [Simply supported mode has zero curvature at both ends](../beam-modes-simply-supported-mode-and-clamped-fre/beam-mode-curvature-zero.md)

## Expansion

Attach the termwise check of the hinged end conditions and zero initial velocity, and the evaluation at $t=0$ using $T_n(0)=1$, in Lebl, §5.2, pp. 283–284.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §5.2, equation (5.5), p. 282, the sine expansion and temporal factors on p. 283, and the initial displacement and frequency discussion on p. 284.
