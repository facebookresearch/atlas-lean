# Formal Weierstrass preparation over a complete local ring

Let $(A,\mathfrak m)$ be a commutative local ring with identity, complete and separated
in its $\mathfrak m$-adic topology. Let $g\in A[[X]]$ have nonzero image in
$(A/\mathfrak m)[[X]]$. There are a polynomial $P\in A[X]$ and an invertible series
$u\in A[[X]]$ such that

$$ g=P u, $$

where $P$ is monic and every coefficient below its leading coefficient belongs to
$\mathfrak m$. A monic constant is allowed. The coefficient ring need not be a
domain or Noetherian.

## Sources

- Jesse Elliott, *Factoring formal power series over principal ideal domains*, Trans. Amer. Math. Soc. 366 (2014), no. 8, 3997–4019. In [arXiv:1107.4860v4](https://arxiv.org/pdf/1107.4860v4), Theorem 1.3, p. 3, applies with the powers of the maximal ideal as the filtration.
- Marcel Mohyla, [*The Iwasawa Algebra*](https://math.uni.lu/~wiese/teaching/Iwasawa-files/IwasawaAlgebra.pdf), seminar notes of May 14, 2008, Definition 4.1, p. 1, and Corollary 4.4, p. 2, for the distinguished polynomial and unit over $\mathbb Z_p$.
- Pinned formal statement: [PowerSeries.exists_isWeierstrassFactorization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L808 "PowerSeries.exists_isWeierstrassFactorization").
