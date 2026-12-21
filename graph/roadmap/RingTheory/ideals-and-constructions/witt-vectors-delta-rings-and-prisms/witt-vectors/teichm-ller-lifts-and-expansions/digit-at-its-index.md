# The Witt coordinate at the shift index of a Teichmüller digit

Let $p$ be prime and let $R$ be a commutative ring of characteristic $p$ with identity. For $a\in R$ let $[a]$ be its Teichmüller lift to the $p$-typical Witt ring $W_p(R)$. For every integer $n\geq0$, the Witt coordinate at index $n$ of $[a]p^n$ is $a^{p^n}$. The factor $p^n$ here is formed in the Witt ring, whereas the power of $a$ is taken in $R$. Perfection of $R$ is not assumed.

## Sources

- Lars Hesselholt, [*The big de Rham-Witt complex*](https://arxiv.org/pdf/1006.3125v1), arXiv:1006.3125v1 (16 June 2010), §1, Lemma 1.12, p. 11, for multiplication by $p$ as Verschiebung after Frobenius over an algebra of characteristic $p$.
- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1 (26 September 2014), proof of Theorem 5.14, equation (5.2) and the subsequent calculation with representatives, p. 21, in the perfect-ring setting; the pinned coordinate identity does not need perfection.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [WittVector.teichmuller_mul_pow_coeff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/TeichmullerSeries.lean#L72 "WittVector.teichmuller_mul_pow_coeff").
