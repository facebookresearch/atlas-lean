# The inverse map inserts the unit of the intermediate ring

Let $R\to B\xrightarrow{u} C$ be a tower of commutative rings with identity, with the specified $R$-algebra structure on $C$ given by the composite. Let $T$ be a commutative $R$-algebra. Set $V=B\otimes_R T$ and $W=C\otimes_R T$, and let $\phi:V\to W$ send $b\otimes t$ to $u(b)\otimes t$. Fix $e\in V$; parentheses around $e$ or $\phi(e)$ denote the principal ideal in the corresponding ring. Denote the canonical $C$-algebra isomorphism $C\otimes_B(V/(e))\to W/(\phi(e))$ by $\psi$. For $c\in C$ and $t\in T$,

$$\psi^{-1}\bigl([c\otimes_R t]\bigr)=c\otimes_B[1_B\otimes_R t].$$

The input brackets are taken in $W/(\phi(e))$. On the right, $1_B\otimes_R t$ is first reduced in $V/(e)$ and then tensored with $c$ over $B$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.tensorQuotientTensorEquiv_symm_tmul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Quotient.lean#L188 "Algebra.tensorQuotientTensorEquiv_symm_tmul").
