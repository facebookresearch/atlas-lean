# Local transformation from a momentum–position generator

Let $S_2(P,q)$ be a smooth real function near $(P_0,q_0)\in\mathbb R^n\times\mathbb R^n$. If the mixed matrix $(\partial^2 S_2/\partial P_j\partial q_i)_{ij}$ is invertible there, solve $p=\partial_qS_2(P,q)$ locally for $P=P(p,q)$ near $(p_0,q_0)$, where $p_0=\partial_qS_2(P_0,q_0)$. With $Q=\partial_PS_2(P(p,q),q)$, the map $(p,q)\mapsto(P(p,q),Q)$ is a local canonical transformation, preserving $\sum_i dp_i\wedge dq_i$.

## Depends on

- [Generator of a change of phase coordinates](generator-of-a-change-of-phase-coordinates.md)
- [Coordinate Derivative](../../coordinate-derivative.md)
- [Hessian matrix](../../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)
- [Continuous differentiability on a set](../../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Standard Symplectic Form](../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/standard-symplectic-form.md)

## Proof depends on

- [Coordinate derivatives for a momentum–position generator](coordinate-derivatives-for-a-momentum-position-generator.md)
- [Implicit function theorem](../../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): the unknown is the new momentum $P$, with the old $(p,q)$ as parameters.
- [An exact momentum-form difference gives a canonical map](an-exact-momentum-form-difference-gives-a-canonical-map.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=255), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §8.4, p. 244, (8.66)–(8.68), with the differential identity on p. 243.

## Related topics

- [Jacobi's complete integral theorem](../jacobi-complete-integral-theorem.md): the Hamilton–Jacobi theorem additionally requires a complete integral and yields constants of motion; neither is assumed here.
