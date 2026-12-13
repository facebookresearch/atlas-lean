# James' submodule theorem

Throughout, $\lambda$ is a partition of $n$, $M^\lambda$ is the complex permutation module on the row tabloids of shape $\lambda$ with the Hermitian inner product making the tabloids orthonormal, $C(t)$ is the column stabilizer of a $\lambda$-tableau $t$, $b_t=\sum_{h\in C(t)}\operatorname{sgn}(h)h$, the polytabloid is $e(t)=\{t\}b_t$, and $S^\lambda\subseteq M^\lambda$ is their span, as in [the Specht subrepresentation](../../../../../../RepresentationTheory/finite-group-representations/tabloid-specht-modules-on-occupied-boards/specht-subrepresentation.md), where the span is written `Specht`. Theorem 3.4 and Lemma 3.3 of the source hold over an arbitrary field, and its Corollary 3.5 over a field of characteristic zero; only the complex case is recorded here.

Every $\mathbb CS_n$-submodule $U$ of $M^\lambda$ satisfies either $U\supseteq S^\lambda$ or $U\subseteq(S^\lambda)^\perp$, the orthogonal complement being taken for that inner product.

It follows that $S^\lambda$ is irreducible: a non-zero submodule $U$ of $S^\lambda$ is a submodule of $M^\lambda$, so either $U\supseteq S^\lambda$ or $U\subseteq S^\lambda\cap(S^\lambda)^\perp$, and the second is zero because the Hermitian form is positive definite. The module is non-zero, since $e(t)$ is a sum of $|C(t)|$ distinct tabloids. Over any field of characteristic zero the same conclusion holds, by the source's second argument: the Gram matrix of the form on a basis of polytabloids has integer entries, and the rank of a matrix is unchanged under extension of the field, so that rank is the one it has over $\mathbb Q$, where the form is positive definite. In positive characteristic the form can be degenerate on $S^\lambda$, and $S^\lambda$ need not be irreducible.

## Depends on

- [Tabloid space](../../../../../../RepresentationTheory/finite-group-representations/tabloid-specht-modules-on-occupied-boards/tabloid-space.md), for $M^\lambda$ and its inner product
- [Specht subrepresentation](../../../../../../RepresentationTheory/finite-group-representations/tabloid-specht-modules-on-occupied-boards/specht-subrepresentation.md), for $S^\lambda$

## Sources

- M. Wildon, [*Representation theory of the symmetric group*](https://www.ma.rhul.ac.uk/~uvah099/Maths/Sym/SymGroup2014.pdf), lecture notes dated first term 2011/12 and revised October 2013, in the file `SymGroup2014.pdf` whose PDF was produced on 5 April 2018; read 12 December 2026: Theorem 3.4, James' Submodule Theorem, with Lemma 3.3 and the identity $M^\lambda b_t=\langle e(t)\rangle$ before it; Corollary 3.5 with both of its arguments, including footnote 2, that the rank of a matrix is unchanged under extension of the field; the remark after Definition 2.4 (p. 6), that a polytabloid is a sum of $|C(t)|$ distinct tabloids; and Example 3.2 (pp. 10–11), where the form vanishes identically on $S^{(2,2)}$ over a field of characteristic $2$, and over a field of characteristic $3$ has radical $S^{(2,2)}\cap(S^{(2,2)})^\perp=\langle x+y\rangle$, a trivial submodule, so that $S^{(2,2)}$ is reducible there.
