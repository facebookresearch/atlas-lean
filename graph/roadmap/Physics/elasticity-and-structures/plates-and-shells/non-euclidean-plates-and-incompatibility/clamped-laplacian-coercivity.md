# Hessian identity and coercivity of the clamped Laplacian form

Let $\omega\subset\mathbb R^2$ be a bounded Lipschitz domain and $V=H^2_0(\omega)$ the real clamped Sobolev space. Denote the weak Hessian by $D^2u=(\partial_{ij}u)_{i,j=1}^2$ and its trace by $\Delta u$. For all $u,z\in V$ the clamped form satisfies

$$
a(u,z)=\int_\omega \Delta u\,\Delta z\,dx
      =\int_\omega \sum_{i,j=1}^2 \partial_{ij}u\,\partial_{ij}z\,dx.
$$

There is a constant $c>0$ depending only on $\omega$ such that

$$
\|\Delta u\|_{L^2(\omega)}\ge c\,\|u\|_{H^2(\omega)}
\qquad (u\in V).
$$

Here the squared $H^2$ norm is the integral of $|u|^2+|\nabla u|^2+\sum_{i,j=1}^2|\partial_{ij}u|^2$, counting both off-diagonal entries.

## Depends on

- [Weak form of the clamped biharmonic equation](weak-clamped-biharmonic-equation.md)
- [Sobolev class on a domain](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Integration identity for the formal transpose](../../../../Analysis/distributions/distributional-derivatives/integration-identity-for-the-formal-transpose.md)
- [Commutation of mixed partials for smooth functions](../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Approximation by compactly supported tests in the zero-boundary space](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Poincaré inequality for zero boundary values](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/poincare-inequality-for-w1p0.md)
- [Hölder's inequality for integrals](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)

## Sources

- J. Droniou, B. P. Lamichhane and D. Shylaja, Journal of Scientific Computing 78 (2019), 1405–1437, [arXiv:1803.06985v3, §2, (2.3), p. 3 and §2.1.1, discussion following (2.4), p. 4](https://arxiv.org/pdf/1803.06985v3#page=3). The two choices of the tensor in that discussion give the Laplacian and Hessian forms.
- F. Gazzola, H.-C. Grunau and G. Sweers, Springer Lecture Notes in Mathematics 1991 (2010), [authors' text, §2.2.1, (2.3), p. 27 and (2.10)–(2.12) with the density argument on p. 29](https://gazzola.faculty.polimi.it/book_GGS.pdf#page=41), for the norm convention and integration by parts on the zero-boundary space.
