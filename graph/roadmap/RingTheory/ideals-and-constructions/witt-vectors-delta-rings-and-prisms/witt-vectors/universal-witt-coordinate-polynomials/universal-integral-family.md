# Universal integral coordinates for a polynomial on ghosts

For a prime $p$, write $W_n(Z)=\sum_{j=0}^n p^j Z_j^{p^{n-j}}$. For each input label $i$ in a set $I$, let $X_i=(X_{i,0},X_{i,1},\ldots)$ be its own sequence of indeterminates. Fix $\Phi\in\mathbb Z[T_i:i\in I]$. There is a unique family $(P_n)_{n\ge0}$ in $\mathbb Z[X_{i,j}:i\in I,\ j\in\mathbb N]$ satisfying, simultaneously for all $n$,

$$\sum_{j=0}^n p^j P_j^{\,p^{n-j}}=\Phi\big((W_n(X_i))_{i\in I}\big).$$

Uniqueness means equality of the polynomials with integer coefficients, not uniqueness of solutions to a system of ghost equations in some chosen coefficient ring.

## Sources

- J. Commelin and R. Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2 (23 December 2020), §4.2, Theorem 4.2.3, p. 6, for a polynomial in two variables over the integers. The pinned theorem permits an arbitrary set of input labels.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [wittStructureInt_existsUnique](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/StructurePolynomial.lean#L318 "wittStructureInt_existsUnique").
