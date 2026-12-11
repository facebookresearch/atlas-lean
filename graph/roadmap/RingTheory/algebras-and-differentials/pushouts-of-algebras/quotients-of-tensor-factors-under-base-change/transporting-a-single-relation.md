# Transporting a single relation through a second change of scalars

Let $R\to B\xrightarrow{u} C$ be a tower of commutative rings with identity, with the specified $R$-algebra structure on $C$ given by the composite. Let $T$ be a commutative $R$-algebra. Set $V=B\otimes_R T$ and $W=C\otimes_R T$, and let $\phi:V\to W$ send $b\otimes t$ to $u(b)\otimes t$. Fix $e\in V$; parentheses around $e$ or $\phi(e)$ denote the principal ideal in the corresponding ring.

Extending the coefficients of $V/(e)$ from $B$ to $C$ gives a canonical $C$-algebra isomorphism

$$\psi:C\otimes_B(V/(e))\;\xrightarrow{\ \sim\ }\;W/(\phi(e)).$$

The relation $e$ is an arbitrary tensor, not necessarily a pure tensor or the image of an element of $T$. Its image $\phi(e)$ is allowed to be zero.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), Remark 10.5(a), p. 42, for changing the coefficients of polynomial relations in a finite presentation. The arbitrary relation in an already extended algebra and the two stages of scalar extension are covered by the pinned declaration.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.tensorQuotientTensorEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Quotient.lean#L164 "Algebra.tensorQuotientTensorEquiv").
