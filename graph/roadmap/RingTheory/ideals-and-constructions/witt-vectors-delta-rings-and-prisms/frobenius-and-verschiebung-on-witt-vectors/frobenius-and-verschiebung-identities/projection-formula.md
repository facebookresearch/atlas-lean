# The projection formula for Verschiebung

Let $R$ be a commutative ring with identity, let $p$ be prime, and write $F$ and $V$ for the Witt Frobenius and Verschiebung on the $p$-typical Witt ring $W_p(R)$. For any two Witt vectors $x,y\in W_p(R)$,

$$V\bigl(x\,F(y)\bigr)=V(x)\,y.$$

Both products are Witt products. It is the factor $y$ inside $V$ that is first acted on by $F$.

## Sources

- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1, 26 September 2014, Proposition 5.10(2), p. 18, specialized to the $p$-typical index set with the two variables interchanged.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [WittVector.verschiebung_mul_frobenius](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Identities.lean#L102 "WittVector.verschiebung_mul_frobenius").
