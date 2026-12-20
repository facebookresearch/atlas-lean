# Rational ghost polynomials determine a unique coordinate family

For a prime $p$, write $W_n(Z)=\sum_{j=0}^n p^j Z_j^{p^{n-j}}$. For each input label $i$ in a set $I$, let $X_i=(X_{i,0},X_{i,1},\ldots)$ be its own sequence of indeterminates. Let $\Phi\in\mathbb Q[T_i:i\in I]$. There is exactly one sequence of polynomials $Q_n\in\mathbb Q[X_{i,j}:i\in I,\ j\in\mathbb N]$ such that for every $n\ge0$,

$$W_n(Q_0,\ldots,Q_n)=\Phi\big((W_n(X_i))_{i\in I}\big).$$

On the right each $T_i$ is replaced by the $n$th ghost of input $i$; on the left the same ghost polynomial is applied to the output coordinates. These are identities of polynomials, and $I$ need not be finite.

## Sources

- J. Commelin and R. Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2 (23 December 2020), §4.2, Lemma 4.2.2, p. 6: the displayed informal statement uses two inputs, and the formal statement immediately following it uses an arbitrary input index type.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [wittStructureRat_existsUnique](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/StructurePolynomial.lean#L154 "wittStructureRat_existsUnique").
