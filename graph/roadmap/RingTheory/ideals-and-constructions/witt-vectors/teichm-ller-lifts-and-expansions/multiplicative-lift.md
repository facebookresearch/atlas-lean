# The multiplicative Teichmüller lift

Fix a prime $p$ and a commutative ring $R$ with identity. Write $W_p(R)$ for its ring of infinite $p$-typical Witt vectors, with Witt coordinates numbered from zero. The **Teichmüller lift** is the homomorphism of multiplicative monoids

$$
R\longrightarrow W_p(R),\qquad a\longmapsto [a]=(a,0,0,\ldots).
$$

Thus the operation specified here preserves products and the identity; additivity is not part of its definition. There is no characteristic or perfection hypothesis on $R$.

## Sources

- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1 (26 September 2014), Definition 4.6 and Proposition 4.7, p. 14, specialized to the indices $1,p,p^2,…$ as in Remark 2.8, p. 6.
- Lars Hesselholt, [*The big de Rham-Witt complex*](https://arxiv.org/pdf/1006.3125v1), arXiv:1006.3125v1 (16 June 2010), §1, p. 7, the representative and its multiplicativity; p. 10, the prime-power truncation set.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [WittVector.teichmuller](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Teichmuller.lean#L93 "WittVector.teichmuller").
