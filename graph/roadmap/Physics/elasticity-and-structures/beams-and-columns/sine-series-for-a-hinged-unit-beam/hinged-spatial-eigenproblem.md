# Spatial eigenproblem of a hinged unit beam

A real number $\lambda$ is a spatial eigenvalue for the hinged beam of length $1$ if there is a real function $X$, not identically zero, satisfying

$$X^{(4)}(x)=\lambda X(x)\quad(0<x<1),\qquad X(0)=X''(0)=X(1)=X''(1)=0.$$

Such an $X$ is a spatial eigenfunction for $\lambda$. The endpoint values and second derivatives are those of the beam profile from within the interval.

## Depends on

- [Hinged unit beam released from rest](hinged-unit-beam-released-from-rest.md): the boundary conditions here are the conditions on its separated spatial factor.
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the superscript $(4)$ denotes four successive ordinary derivatives in $x$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §5.2, p. 282 (spatial factor of (5.5)) and p. 283 (four boundary conditions and the nonzero eigenfunction requirement).
