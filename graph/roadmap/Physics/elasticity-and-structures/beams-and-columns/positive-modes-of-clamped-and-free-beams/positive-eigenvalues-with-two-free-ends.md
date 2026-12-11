# Positive eigenvalues with two free ends

For the beam free at $x=0$ and $x=L$, the positive spatial eigenvalues are the same as for two clamped ends: they are the values $k^4$ for $k>0$ satisfying $\cosh(kL)\cos(kL)=1$. The shapes need not be the same. The free-free eigenfunction at such a root is in the family

$$X(x)=A(\cosh(kx)+\cos(kx))+B(\sinh(kx)+\sin(kx)),$$

where $(A,B)\ne(0,0)$ satisfies $X''(L)=X^{(3)}(L)=0$.

## Depends on

- [Spatial modes with like beam ends](spatial-modes-with-like-beam-ends.md)
- [Mode Family](../beam-modes-simply-supported-mode-and-clamped-fre/mode-family.md)

## Proof depends on

- [Positive-parameter profiles at a left beam end](positive-parameter-profiles-at-a-left-beam-end.md)
- [Positive eigenvalues for two clamped ends](positive-eigenvalues-for-two-clamped-ends.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the free profile’s second and third derivatives at $L$ give the clamped profile’s value and slope there, up to the common nonzero scale $k^2$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=149), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.2.2, Example 4.2.8, p. 139, free-free comparison and spatial profile after the graph following (4.2.47), referring to the clamped-clamped equation (4.2.46).
