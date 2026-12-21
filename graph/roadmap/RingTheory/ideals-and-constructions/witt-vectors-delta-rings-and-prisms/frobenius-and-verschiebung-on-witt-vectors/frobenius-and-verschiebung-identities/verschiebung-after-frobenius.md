# Verschiebung after Frobenius in characteristic p

Let $p$ be a prime and let $R$ be a commutative ring with identity of characteristic $p$. Write $W_p(R)$ for its $p$-typical Witt ring, $F$ for the Witt Frobenius and $V$ for Verschiebung. Then every $x\in W_p(R)$ satisfies

$$V(F(x))=p\,x.$$

Here the characteristic assumption is on $R$, whereas multiplication by $p$ takes place in $W_p(R)$. The coefficient ring need not be perfect.

## Sources

- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1, 26 September 2014, Remark 5.11, p. 19, for the reverse composition when $pR=0$, specialized to the $p$-typical index set.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [WittVector.verschiebung_frobenius](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Identities.lean#L141 "WittVector.verschiebung_frobenius").
