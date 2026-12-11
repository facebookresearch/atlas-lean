# The forward map combines the two scalar coefficients

Let $R\to B\xrightarrow{u} C$ be a tower of commutative rings with identity, with the specified $R$-algebra structure on $C$ given by the composite. Let $T$ be a commutative $R$-algebra. Set $V=B\otimes_R T$ and $W=C\otimes_R T$, and let $\phi:V\to W$ send $b\otimes t$ to $u(b)\otimes t$. Fix $e\in V$; parentheses around $e$ or $\phi(e)$ denote the principal ideal in the corresponding ring. Denote the canonical $C$-algebra isomorphism $C\otimes_B(V/(e))\to W/(\phi(e))$ by $\psi$. For $c\in C$, $b\in B$ and $t\in T$,

$$\psi\bigl(c\otimes_B[(b\otimes_R t)]\bigr)=\bigl[(c\,u(b))\otimes_R t\bigr].$$

Brackets in the input mean reduction modulo $(e)$; the output is reduced modulo $(\phi(e))$. The scalar $b$ is mapped into $C$ before it is multiplied by $c$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.tensorQuotientTensorEquiv_tmul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Quotient.lean#L181 "Algebra.tensorQuotientTensorEquiv_tmul").
