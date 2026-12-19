# The rational recursion isolates one output coordinate at a time

For a prime $p$, write $W_n(Z)=\sum_{j=0}^n p^j Z_j^{p^{n-j}}$. For each input label $i$ in a set $I$, let $X_i=(X_{i,0},X_{i,1},\ldots)$ be its own sequence of indeterminates. Given $\Phi\in\mathbb Q[T_i:i\in I]$, denote its rational Witt coordinate polynomials by $Q_n$, so that $W_n(Q)=\Phi((W_n(X_i))_i)$. For every natural $n$,

$$Q_n=\frac{1}{p^n}\left(\Phi\big((W_n(X_i))_{i\in I}\big)-\sum_{j=0}^{n-1}p^jQ_j^{\,p^{n-j}}\right).$$

Only coordinates with $j<n$ occur in the subtracted sum. For $n=0$ the sum is empty and the divisor is $1$. Division in this formula is in the rational polynomial ring.

## Sources

- J. Commelin and R. Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2 (23 December 2020), §4.2, equation (4.2.1) and the change-of-coordinates discussion before Lemma 4.2.2, p. 6, for the Witt polynomials and their inverse coordinate system over the rationals. The explicit recursion above is the pinned identity.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [wittStructureRat_rec](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/StructurePolynomial.lean#L180 "wittStructureRat_rec").
