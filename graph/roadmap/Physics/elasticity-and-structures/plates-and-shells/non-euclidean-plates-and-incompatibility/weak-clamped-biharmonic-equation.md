# Weak form of the clamped biharmonic equation

Let $\omega\subset\mathbb R^2$ be a bounded Lipschitz domain. Write $V=H^2_0(\omega)$ for the closure of the real smooth compactly supported functions in $H^2(\omega)=W^{2,2}(\omega)$. Write $H^{-2}(\omega)=V^*$ for its continuous dual, with $\langle f,z\rangle=f(z)$.

For $u,z\in V$ put

$$
a(u,z)=\int_\omega \Delta u\,\Delta z\,dx,
\qquad \Delta u=\partial_{11}u+\partial_{22}u,
$$

using weak derivatives in the two Cartesian coordinates. Given $f\in H^{-2}(\omega)$, a **weak solution** of $\Delta^2u=f$ with clamped boundary conditions is an element $u\in V$ such that

$$
a(u,z)=\langle f,z\rangle\qquad\text{for every }z\in V.
$$

## Depends on

- [Bounded Lipschitz domain](../../../../Analysis/partial-differential-equations/elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)
- [Zero-boundary Sobolev spaces](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Weak derivatives on an open set](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [Hölder's inequality for integrals](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)

## Proof depends on

None.

## Sources

- F. Gazzola, H.-C. Grunau and G. Sweers, Springer Lecture Notes in Mathematics 1991 (2010), [authors' text, §2.2.1, (2.9)–(2.10) and Theorem 2.1, pp. 28–29](https://gazzola.faculty.polimi.it/book_GGS.pdf#page=42), and [§2.4.2, pp. 37–38, Dirichlet choice of the test space and (2.40)–(2.42)](https://gazzola.faculty.polimi.it/book_GGS.pdf#page=51), for the definition with order four.
- E. Fabbrini, A. A. León Baldelli and P. Cesana, Applied Mathematical Modelling 148 (2025), 116234, [arXiv:2501.15959v1, §1.2, (1), p. 3](https://arxiv.org/pdf/2501.15959v1#page=3), [§2, Theorem 2.1, p. 4](https://arxiv.org/pdf/2501.15959v1#page=4) and [Appendix A.1, Proposition A.1, definition of the load potential on p. 18](https://arxiv.org/pdf/2501.15959v1#page=18), for the clamped spaces, pairing and dual load in the plate problem.
