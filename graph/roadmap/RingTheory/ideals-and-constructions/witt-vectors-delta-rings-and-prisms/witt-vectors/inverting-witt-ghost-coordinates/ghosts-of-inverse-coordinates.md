# The recovered coordinates have the prescribed ghosts

Let $R$ be a commutative ring with identity and let the image in $R$ of a natural number $d$ be a unit. Write $W_n(X)=\sum_{i=0}^n d^i X_i^{d^{n-i}}$ for the $n$th Witt polynomial, and let $U_n\in R[Y_0,Y_1,\ldots]$ be the polynomials in independent ghost variables $Y_j$ defined recursively by $U_n=\bigl(Y_n-\sum_{i<n}d^iU_i^{d^{n-i}}\bigr)d^{-n}$, so that $U_n$ involves only $Y_0,\ldots,Y_n$. For every $n\geq 0$,

$$W_n\bigl(U_0(Y),\ldots,U_n(Y)\bigr)=Y_n.$$

This is an identity in the polynomial ring over $R$. Substitution starts with formal ghost values, computes coordinates, and then recovers the original ghost value at position $n$.

## Related results

- [Recovering a coordinate recursively from formal ghosts](inverse-recursion.md)

## Sources

- Johan Commelin and Robert Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2, §4.2, p. 6, discussion preceding Lemma 4.2.2, for the two inverse substitutions over the rationals with a prime parameter. The pinned theorem below only requires $d$ to be a unit in $R$.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [bind₁_xInTermsOfW_wittPolynomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/WittPolynomial.lean#L259 "bind₁_xInTermsOfW_wittPolynomial").
