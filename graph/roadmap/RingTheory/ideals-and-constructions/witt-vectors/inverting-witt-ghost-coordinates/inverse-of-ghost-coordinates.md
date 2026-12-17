# Decoding the ghosts recovers the original coordinate

Let $R$ be a commutative ring with identity in which the image of the natural number $d$ is invertible. Starting with indeterminates $X_0,X_1,\ldots$, form their Witt polynomials $W_j(X)=\sum_{i=0}^{j}d^i X_i^{d^{j-i}}$. If $U_n$ denotes the inverse coordinate polynomial in independent ghost variables, then for every $n\geq0$,

$$U_n\bigl(W_0(X),\ldots,W_n(X)\bigr)=X_n.$$

Here the substitution starts with the original coordinates: it forms their ghosts and decodes them. The equality holds as polynomials, not just after evaluation on a particular sequence.

## Related results

- [Recovering a coordinate recursively from formal ghosts](inverse-recursion.md)

## Sources

- Johan Commelin and Robert Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2, §4.2, p. 6, discussion preceding Lemma 4.2.2, for this direction of the change of coordinates over the rationals with a prime parameter. The pinned statement treats every invertible natural parameter.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [bind₁_wittPolynomial_xInTermsOfW](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/WittPolynomial.lean#L268 "bind₁_wittPolynomial_xInTermsOfW").
