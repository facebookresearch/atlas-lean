# The other coordinates of a shifted Teichmüller digit

Let $R$ be a commutative ring with identity of characteristic a prime $p$. Denote by $[a]$ the $p$-typical Teichmüller lift of $a\in R$. Take nonnegative integers $m,n$ with $m\ne n$. The Witt vector obtained by multiplying $[a]$ by $p^n$ in $W_p(R)$ has Witt coordinate zero at index $m$. This also includes $n=0$ and any positive $m$. No invertibility of Frobenius on $R$ is required.

## Sources

- Lars Hesselholt, [*The big de Rham-Witt complex*](https://arxiv.org/pdf/1006.3125v1), arXiv:1006.3125v1 (16 June 2010), §1, Lemma 1.12, p. 11, for the shift underlying multiplication by $p$ in characteristic $p$.
- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1 (26 September 2014), proof of Theorem 5.14, p. 21, equation (5.2) and its application to a representative; the calculation there is in a perfect ring, whereas the stated vanishing holds over any commutative ring of characteristic $p$.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [WittVector.teichmuller_mul_pow_coeff_of_ne](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/TeichmullerSeries.lean#L76 "WittVector.teichmuller_mul_pow_coeff_of_ne").
