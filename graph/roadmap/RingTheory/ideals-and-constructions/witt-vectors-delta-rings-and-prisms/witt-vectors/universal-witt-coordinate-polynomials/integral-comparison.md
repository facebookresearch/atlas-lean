# Integral inputs give integral coefficients in the rational construction

For a prime $p$, write $W_n(Z)=\sum_{j=0}^n p^j Z_j^{p^{n-j}}$. For each input label $i$ in a set $I$, let $X_i=(X_{i,0},X_{i,1},\ldots)$ be its own sequence of indeterminates. Let $\Phi\in\mathbb Z[T_i:i\in I]$, let $\Phi_{\mathbb Q}$ denote its coefficientwise image over $\mathbb Q$, and denote the [universal integral family](universal-integral-family.md) and the rational Witt coordinate construction by $P_n$ and $Q_n$, respectively. These constructions apply $\Phi$ to the input ghosts and express the resulting ghosts in output coordinates. For every natural $n$ one has, in $\mathbb Q[X_{i,j}:i\in I,\ j\in\mathbb N]$,

$$\big(P_n(\Phi)\big)_{\mathbb Q}=Q_n(\Phi_{\mathbb Q}).$$

In particular the denominators in the rational recursion cancel coefficient by coefficient for an integral input polynomial. This is not a claim of integrality for arbitrary rational $\Phi$.

## Sources

- J. Commelin and R. Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2 (23 December 2020), §4.2, paragraph between Lemma 4.2.2 and Theorem 4.2.3, p. 6, for integrality of the rational solutions for integral inputs in the two-variable presentation.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [map_wittStructureInt](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/StructurePolynomial.lean#L267 "map_wittStructureInt").
