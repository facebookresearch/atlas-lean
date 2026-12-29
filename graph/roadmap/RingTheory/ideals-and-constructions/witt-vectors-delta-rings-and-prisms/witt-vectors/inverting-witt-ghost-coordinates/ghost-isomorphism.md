# The ghost map is a ring isomorphism when the prime is a unit

Let $p$ be prime and let $R$ be a commutative ring with identity in which $p$ is invertible. The ghost map is a ring isomorphism

$$W_p(R)\;\longrightarrow\;R^{\mathbb N},\qquad x\longmapsto (w_0(x),w_1(x),\ldots),$$

where $W_p(R)$ is the $p$-typical Witt ring, $w_n(x)=\sum_{i=0}^n p^i x_i^{p^{n-i}}$, and addition and multiplication in $R^{\mathbb N}$ are pointwise. Every prescribed sequence of ghost values thus comes from exactly one Witt vector. The assumption is invertibility of $p$ in $R$, not just injectivity of multiplication by $p$.

## Related results

- [Ghost components determine Witt vector coefficients](../coeff-eq-coeff-of-forall-ghost-component.md)
- [Ghost data compatible with a Frobenius lift come from a Witt vector](../exists-forall-ghost-component-eq-of-sub.md)

## Sources

- Johan Commelin and Robert Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2, §2.3, p. 3, for the ring of sequences with pointwise operations and the ghost isomorphism when $p$ is invertible.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [WittVector.ghostEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Basic.lean#L328 "WittVector.ghostEquiv").
