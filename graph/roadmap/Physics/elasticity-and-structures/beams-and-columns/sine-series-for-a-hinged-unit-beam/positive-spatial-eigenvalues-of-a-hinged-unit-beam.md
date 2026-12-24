# Positive spatial eigenvalues of a hinged unit beam

Let $\lambda>0$ be real and put $\omega=\lambda^{1/4}>0$. Then $\lambda$ is a [spatial eigenvalue](hinged-spatial-eigenproblem.md) if and only if $\omega=n\pi$ for some integer $n\ge1$; in that case the spatial eigenfunctions for $\lambda$ are exactly the nonzero scalar multiples of $x\mapsto\sin(n\pi x)$.

## Depends on

- [Spatial eigenproblem of a hinged unit beam](hinged-spatial-eigenproblem.md)

## Proof depends on

- [General solution of the fourth-order spatial equation](general-solution-of-the-fourth-order-spatial-equation.md)
- [Simply supported beam mode](../beam-modes-simply-supported-mode-and-clamped-fre/beam-mode.md)
- [Fourth spatial derivative of a beam mode](../beam-modes-simply-supported-mode-and-clamped-fre/beam-mode-iterated-deriv-four.md)
- [A beam mode vanishes at the left support](../beam-modes-simply-supported-mode-and-clamped-fre/beam-mode-zero-left.md)
- [A beam mode vanishes at the right support](../beam-modes-simply-supported-mode-and-clamped-fre/beam-mode-zero-right.md)
- [Simply supported mode has zero curvature at both ends](../beam-modes-simply-supported-mode-and-clamped-fre/beam-mode-curvature-zero.md)
- [Left-hinge reduction of the positive-parameter spatial solution](left-hinge-reduction-of-the-positive-parameter-spatial-solution.md)
- [Right-hinge constraints on the reduced spatial solution](right-hinge-constraints-on-the-reduced-spatial-solution.md)

## Expansion

The left-hinge conditions reduce the general solution to an exponential difference plus a sine. The right-hinge conditions eliminate the exponential term and force the remaining sine term to vanish at the right endpoint. The derivation of the general fourth-order solution remains the outstanding prerequisite.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.12, §5.2, p. 283.
