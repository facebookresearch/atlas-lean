# Spatial eigenvalues and eigenfunctions of a hinged unit beam

For $X^{(4)}=\lambda X$ on $(0,1)$ with $X=X''=0$ at both endpoints, the spatial eigenvalues are precisely

$$\lambda_n=(n\pi)^4,\qquad n=1,2,3,\ldots.$$

For each $n$ the corresponding eigenfunctions are the nonzero scalar multiples of $x\mapsto\sin(n\pi x)$.

## Depends on

- [Spatial eigenproblem of a hinged unit beam](hinged-spatial-eigenproblem.md)
- [Sine basis functions on $(0, 1)$](../../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-basis-fun.md): the same spatial shapes, without the $\sqrt2$ normalization.

## Proof depends on

- [Mode Family](../beam-modes-simply-supported-mode-and-clamped-fre/mode-family.md): for a positive fourth root the spatial calculation starts with two trigonometric and two exponential terms, equivalently two trigonometric and two hyperbolic terms.
- [No nonpositive spatial eigenvalues of a hinged unit beam](no-nonpositive-spatial-eigenvalues-of-a-hinged-unit-beam.md)
- [Positive spatial eigenvalues of a hinged unit beam](positive-spatial-eigenvalues-of-a-hinged-unit-beam.md)
- [Real power with a reciprocal exponent](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-inv-eq.md): for $\lambda>0$ and each integer $n\ge1$, $\lambda^{1/4}=n\pi$ if and only if $\lambda=(n\pi)^4$.
- [Real power with a natural exponent](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-nat-cast.md): the fourth power in this equivalence is the ordinary integer power.
- [Real powers of a positive number are positive](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-pos-of-pos.md): each proposed $\lambda_n$ lies in the positive case.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §5.2, pp. 282–283, the spatial equation after (5.5) and the eigenvalue calculation on p. 283.
- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf#page=282), ed. 6, version 6.12 (11 December 2026), §5.2, pp. 282–283. On p. 283 Lebl asserts positivity before Exercise 5.2.1, which asks for a proof from the spatial equation and boundary conditions. The calculation after the exercise lists the eigenvalues and allows any nonzero sine coefficient before choosing it to be one.
