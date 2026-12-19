# Positive spectrum of a beam free at both ends

Let $L>0$ be the length of a uniform beam and let $k>0$. A free mode at $\lambda=k^4$ is a nonzero real function $X\in C^4([0,L])$ satisfying

$$
X^{(4)}=k^4X\quad (0<x<L),\qquad
X''(0)=X^{(3)}(0)=X''(L)=X^{(3)}(L)=0,
$$

with one-sided endpoint derivatives. Such a mode exists if and only if

$$
\cosh(kL)\cos(kL)=1.
$$

Thus the positive spatial eigenvalues are precisely those of the beam clamped at both ends, where $X=X'=0$ at each end. The mode shapes differ: at each such root the free modes are exactly

$$
X(x)=A\bigl(\cosh(kx)+\cos(kx)\bigr)+B\bigl(\sinh(kx)+\sin(kx)\bigr)
$$

with real $(A,B)\ne(0,0)$ satisfying $X''(L)=X^{(3)}(L)=0$. The comparison excludes the zero eigenvalue.

## Depends on

- [Spatial modes with like beam ends](spatial-modes-with-like-beam-ends.md)
- [Mode Family](../beam-modes-simply-supported-mode-and-clamped-fre/mode-family.md)

## Proof depends on

- [Positive-parameter profiles at a left beam end](positive-parameter-profiles-at-a-left-beam-end.md)
- [Mode Family traces](../beam-modes-simply-supported-mode-and-clamped-fre/mode-family-traces.md): the two right-end derivatives for the coefficient vector $(A,B,A,B)$.
- [Positive eigenvalues for two clamped ends](positive-eigenvalues-for-two-clamped-ends.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=149), University of Toronto APM346, snapshot of 7 June 2021 (PDF copyright 2026), §4.2.2, Example 4.2.8, pp. 137–139: (4.2.34)–(4.2.43) for the mode equation and end conditions, (4.2.44)–(4.2.46) for the clamped problem, and the passage spanning the graph after (4.2.47) for the free spectrum and profile. Equation (4.2.47) itself concerns one clamped and one free end.
