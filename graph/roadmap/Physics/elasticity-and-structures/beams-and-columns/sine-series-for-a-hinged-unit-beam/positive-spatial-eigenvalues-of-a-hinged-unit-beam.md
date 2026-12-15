# Positive spatial eigenvalues of a hinged unit beam

Let $\lambda>0$ be real and put $\omega=\lambda^{1/4}>0$. A real function $X$, not identically zero, is a [spatial eigenfunction](hinged-spatial-eigenproblem.md) for $\lambda$ if and only if $\omega=n\pi$ for some integer $n\ge1$, and then $X$ is a nonzero scalar multiple of $x\mapsto\sin(n\pi x)$. Hence the positive [spatial eigenvalues](hinged-spatial-eigenproblem.md) are precisely $\lambda_n=(n\pi)^4$ for $n=1,2,\ldots$.

**Proof.** By the general solution, $X(x)=Ae^{\omega x}+Be^{-\omega x}+C\sin(\omega x)+D\cos(\omega x)$. The endpoint conditions $X(0)=X''(0)=0$ give $D=0$ and $B=-A$; $X(1)=X''(1)=0$ give $C\sin\omega=0$ and $2A\sinh\omega=0$; $\sinh\omega\ne0$ gives $A=0$, so $C\ne0$ and $\sin\omega=0$, hence $\omega=n\pi$ for an integer $n\ge1$. Conversely, for $\omega=n\pi$ the function $\sin(n\pi x)$ satisfies $X^{(4)}=(n\pi)^4X$ and the four endpoint conditions, as the beam-mode pages state for length $1$.

## Depends on

- [Spatial eigenproblem of a hinged unit beam](hinged-spatial-eigenproblem.md)

## Proof depends on

- [General solution of the fourth-order spatial equation](general-solution-of-the-fourth-order-spatial-equation.md): write $X$ as $Ae^{\omega x}+Be^{-\omega x}+C\sin(\omega x)+D\cos(\omega x)$.
- [Simply supported beam mode](../beam-modes-simply-supported-mode-and-clamped-fre/beam-mode.md) for $L=1$: the mode with $L=1$ and $k=n$ has spatial part $\sin(n\pi x)$.
- [Fourth spatial derivative of a beam mode](../beam-modes-simply-supported-mode-and-clamped-fre/beam-mode-iterated-deriv-four.md) for $L=1$: $\sin(n\pi x)$ satisfies $X^{(4)}=(n\pi)^4X$.
- [A beam mode vanishes at the left support](../beam-modes-simply-supported-mode-and-clamped-fre/beam-mode-zero-left.md) for $L=1$: $\sin(n\pi\cdot0)=0$.
- [A beam mode vanishes at the right support](../beam-modes-simply-supported-mode-and-clamped-fre/beam-mode-zero-right.md) for $L=1$: $\sin(n\pi)=0$.
- [Simply supported mode has zero curvature at both ends](../beam-modes-simply-supported-mode-and-clamped-fre/beam-mode-curvature-zero.md) for $L=1$: second derivatives vanish at $x=0$ and $x=1$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §5.2, pp. 282–283, the eigenvalue calculation from the general solution to $\omega=n\pi$ on p. 283.
