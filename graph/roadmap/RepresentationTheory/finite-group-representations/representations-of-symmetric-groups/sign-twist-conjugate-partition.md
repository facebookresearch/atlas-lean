# Tensoring a Specht module with the sign representation

Let $\lambda$ be a [partition](young-diagrams-and-tableaux.md) of a positive integer $n$, and let $\lambda^*$ be its [conjugate partition](../../../Combinatorics/integer-partitions/young-diagrams-statistics/compositions-conjugate-partitions-and-dominance/partition-conjugate.md), whose Young diagram is the reflection of the Young diagram of $\lambda$ that exchanges rows and columns. Let $\mathbb{C}_-$ be the sign representation of $S_n$: the space $\mathbb{C}$ on which $g \in S_n$ acts by multiplication by its sign $(-1)^g$. Then, with $S_n$ acting diagonally on the tensor product, the [Specht modules](specht-module.md) satisfy

$$V_\lambda \otimes \mathbb{C}_- \cong V_{\lambda^*}$$

as representations of $S_n$.

## Depends on

- [Specht module $V_\lambda$](specht-module.md)
- [Conjugate partition](../../../Combinatorics/integer-partitions/young-diagrams-statistics/compositions-conjugate-partitions-and-dominance/partition-conjugate.md)

## Proof depends on

- [The modules $\mathbb{C}[S_n]\, b_\lambda a_\lambda$ and $V_\lambda$ are isomorphic](reversed-young-symmetrizer-module.md)

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, with historical interludes by S. Gerovitch, *Introduction to Representation Theory*, Student Mathematical Library 59, American Mathematical Society, 2011; read in the authors' copy, https://math.mit.edu/~etingof/reprbook.pdf (PDF of 3 June 2024), whose numbering and printed page numbers are used: §5.24, Problem 5.24.1(b), last sentence, p. 135; the sign representation $\mathbb{C}_-$ is introduced in §4.3, p. 65.
- The same statement is Problem 4.68(b), p. 68, of the earlier lecture-notes version, arXiv:0901.0827v5.
