# The ghost identity after changing the coefficient ring

For a prime $p$, write $W_n(Z)=\sum_{j=0}^n p^j Z_j^{p^{n-j}}$. For each input label $i$ in a set $I$, let $X_i=(X_{i,0},X_{i,1},\ldots)$ be its own sequence of indeterminates. Let $R$ be any commutative ring with identity, $\Phi\in\mathbb Z[T_i:i\in I]$, and $P_j$ the universal integral coordinate polynomials for $\Phi$. Write a bar for mapping integer coefficients to $R$. For every natural $n$ the following is an identity in $R[X_{i,j}:i\in I,\ j\in\mathbb N]$:

$$\sum_{j=0}^n (p^j)_R\,\overline{P_j}^{\,p^{n-j}}=\overline\Phi\big((\overline{W_n}(X_i))_{i\in I}\big).$$

The subscript $R$ on $p^j$ denotes its image under $\mathbb Z\to R$. There is no division by $p$ in this identity and no hypothesis on the characteristic of $R$.

## Sources

- J. Commelin and R. Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2 (23 December 2020), §§2.2 and 5.1, pp. 2 and 8, for the use of the integral addition and multiplication polynomials over a commutative coefficient ring; the pinned identity is for any integral input polynomial.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [witt_structure_prop](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/StructurePolynomial.lean#L324 "witt_structure_prop").
