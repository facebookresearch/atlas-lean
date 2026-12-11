# Spatial modes with like beam ends

For a beam of length $L>0$ with constant $K>0$, consider the small-displacement equation $u_{tt}+K u_{xxxx}=0$ on $0<x<L$. A spatial eigenvalue $\lambda$ for a pair of end conditions is a real number for which there is a nonzero real mode shape $X\in C^4([0,L])$ satisfying $X^{(4)}=\lambda X$ in the open interval and those conditions at the endpoints.

At a clamped end the shape and its slope vanish: $X=X'=0$. At a free end the curvature and third derivative vanish: $X''=X^{(3)}=0$. The two problems considered here use the same type of condition at both ends. Endpoint derivatives are taken from inside the interval.

## Depends on

- [Is Clamped Free](../beam-modes-simply-supported-mode-and-clamped-fre/is-clamped-free.md): the clamp and free-end trace pairs are the same local conditions, here applied at two like ends.
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=147), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.2.2, Example 4.2.8, pp. 137–139, (4.2.34)–(4.2.43) and the free-free case following (4.2.47).
