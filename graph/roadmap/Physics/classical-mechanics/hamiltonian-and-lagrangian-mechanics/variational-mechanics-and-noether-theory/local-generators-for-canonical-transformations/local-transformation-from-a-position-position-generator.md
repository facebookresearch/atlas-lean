# Local transformation from a position–position generator

Let $S_1(q,Q)$ be a smooth real function near a pair $(q_0,Q_0)$ of positions in $\mathbb R^n$. If the mixed matrix $(\partial^2 S_1/\partial Q_j\partial q_i)_{ij}$ is invertible there, the equation $p=\partial_q S_1(q,Q)$ determines $Q=Q(p,q)$ locally near $p_0=\partial_qS_1(q_0,Q_0)$, $q=q_0$. With this choice of $Q$, setting $P=-\partial_QS_1(q,Q)$ gives a local canonical change $(p,q)\mapsto(P,Q)$, preserving $\sum_i dp_i\wedge dq_i$.

## Depends on

- [Generator of a change of phase coordinates](generator-of-a-change-of-phase-coordinates.md)
- [Coordinate Derivative](../../coordinate-derivative.md)
- [Hessian matrix](../../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)
- [Continuous differentiability on a set](../../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Standard Symplectic Form](../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/standard-symplectic-form.md)

## Proof depends on

- [Momentum signs for a position–position generator](momentum-signs-for-a-position-position-generator.md)
- [Implicit function theorem](../../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): the unknown is the new position $Q$, with the old $(p,q)$ as parameters.
- [An exact momentum-form difference gives a canonical map](an-exact-momentum-form-difference-gives-a-canonical-map.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=254), AMS GSM 140, author’s preliminary version, §8.4, p. 243: (8.60)–(8.61) give $p=\partial_q S_1$ and $P=-\partial_Q S_1$; (8.62) and the sentence before (8.63) solve locally for $Q$. The first component of the map here uses the sign in (8.61), not the missing minus in (8.63).
