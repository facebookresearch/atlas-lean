# James' submodule theorem

Throughout, $\lambda$ is a partition of $n$, $M^\lambda$ is the complex permutation module on the row tabloids of shape $\lambda$ with the Hermitian inner product making the tabloids orthonormal, $C(t)$ is the column stabilizer of a $\lambda$-tableau $t$, $b_t=\sum_{h\in C(t)}\operatorname{sgn}(h)h$, the polytabloid is $e(t)=\{t\}b_t$, and $S^\lambda\subseteq M^\lambda$ is their span, as in [the board model](../occupied-board-specht-model.md), where it is written $V_\lambda$. The source states these results over an arbitrary field; only the complex case is recorded here.

Every $\mathbb CS_n$-submodule $U$ of $M^\lambda$ satisfies either $U\supseteq S^\lambda$ or $U\subseteq(S^\lambda)^\perp$, the orthogonal complement being taken for that inner product.

It follows that $S^\lambda$ is irreducible: a non-zero submodule $U$ of $S^\lambda$ is a submodule of $M^\lambda$, so either $U\supseteq S^\lambda$ or $U\subseteq S^\lambda\cap(S^\lambda)^\perp$, and the second is zero because the Hermitian form is positive definite. The source also gives a field-free argument: the Gram matrix of the form on a basis of polytabloids has integer entries, so its rank does not depend on the field, and the form stays non-degenerate on $S^\lambda$.

## Depends on

- [Tabloid Specht modules and all-copy subgroups on occupied boards](../occupied-board-specht-model.md)

## Sources

- M. Wildon, [*Representation theory of the symmetric group*](https://www.ma.rhul.ac.uk/~uvah099/Maths/Sym/SymGroup2014.pdf), lecture notes dated first term 2011/12 and revised October 2013, in the file `SymGroup2014.pdf` whose PDF was produced on 5 April 2018; read 12 December 2026: Theorem 3.4, James' Submodule Theorem, with Lemma 3.3 and the identity $M^\lambda b_t=\langle e(t)\rangle$ before it, and Corollary 3.5 with both of its arguments.
