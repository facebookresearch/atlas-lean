# Temporal factors of a hinged unit beam released from rest

Consider the [hinged unit beam released from rest](hinged-unit-beam-released-from-rest.md) with $a>0$. For each integer $n\ge1$, with [spatial eigenvalues](hinged-spatial-eigenpairs.md) $\lambda_n=n^4\pi^4$, the solution of

$$T''+a^4n^4\pi^4T=0\qquad(t>0)$$

with $T'(0)=0$ and $T(0)=1$ is

$$T_n(t)=\cos(n^2\pi^2a^2t).$$

Here $n$ runs over the positive integers, so $n=0$ is excluded; $t=0$ is included for the initial data $T_n(0)=1$ and $T_n'(0)=0$.

## Depends on

- [Hinged unit beam released from rest](hinged-unit-beam-released-from-rest.md)
- [Spatial eigenvalues and eigenfunctions of a hinged unit beam](hinged-spatial-eigenpairs.md)

## Proof depends on

- [Spatial eigenvalues and eigenfunctions of a hinged unit beam](hinged-spatial-eigenpairs.md): the eigenvalues $\lambda_n=n^4\pi^4$ give the temporal equations.
- Lebl §5.2, p. 283: the general solution $T(t)=A\sin(n^2\pi^2a^2t)+B\cos(n^2\pi^2a^2t)$, with $T'(0)=0$ giving $A=0$ and $T(0)=1$ giving $B=1$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §5.2, equation (5.5) on p. 282 for the beam setup, and the temporal equation and factors on p. 283.
