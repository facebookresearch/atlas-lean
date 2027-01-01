# Engelbert-Schmidt criterion for driftless one-dimensional SDEs

A driftless one-dimensional SDE has a weak solution from every point exactly when the set of non-integrability points of $\sigma^{-2}$ lies inside the zero set of $\sigma$.

**Theorem (Engelbert–Schmidt).** Let $\sigma:\mathbb R\to\mathbb R$ be Borel measurable, let $Z(\sigma)=\{x:\sigma(x)=0\}$, and let $I(\sigma)$ be the set of $x\in\mathbb R$ such that $\int_{x-\varepsilon}^{x+\varepsilon}\sigma(y)^{-2}\,dy=\infty$ for every $\varepsilon>0$ (with $\sigma(y)^{-2}=+\infty$ when $\sigma(y)=0$). Consider the equation $dX_t=\sigma(X_t)\,dB_t$, $X_0=x$. Then:

1. a weak solution exists for every initial point $x\in\mathbb R$ if and only if $I(\sigma)\subseteq Z(\sigma)$;
2. for every initial point there is a weak solution that is unique in law if and only if $I(\sigma)=Z(\sigma)$.

## Expansion

Construct candidate solutions as time changes of a Brownian motion W by the inverse of the additive functional A_t = integral of sigma(W_s)^{-2} ds, stopped on hitting I(sigma). Use the occupation-times formula to show A_t is finite before hitting I(sigma) and infinite immediately after, which forces solutions to be absorbed there. When I(sigma) = Z(sigma), show that every solution, after the Dambis-Dubins-Schwarz time change, is of this form, which gives uniqueness in law; when I(sigma) is strictly smaller than Z(sigma), solutions may either stop or not at points of Z(sigma) outside I(sigma), breaking uniqueness.

## Depends on

- [Weak SDE representation of one-dimensional martingale-problem solutions](../../stochastic-differential-equations/weak-sde-representation-of-one-dimensional-marti.md)

## Proof depends on

- [Occupation-times density formula for Brownian motion](../brownian-local-time-and-excursions/occupation-times-density-formula.md)
- [Weak SDE representation of one-dimensional martingale-problem solutions](../../stochastic-differential-equations/weak-sde-representation-of-one-dimensional-marti.md)
- [Dambis-Dubins-Schwarz theorem](../../../martingales/stopping-times-and-martingale-problems/continuous-martingale-structure-theorems/dambis-dubins-schwarz-theorem.md)

## Sources

- H. J. Engelbert and W. Schmidt, On solutions of one-dimensional stochastic differential equations without drift, Zeitschrift fur Wahrscheinlichkeitstheorie und verwandte Gebiete 68 (1985), 287-314, <https://doi.org/10.1007/BF00532642>.
- I. Karatzas and S. E. Shreve, Brownian Motion and Stochastic Calculus, 2nd ed., Springer (1991), Chapter 5, Section 5.5, <https://doi.org/10.1007/978-1-4612-0949-2>.
