# The hooked-square encoding of the Post correspondence problem is correct

A list of dominoes with nonempty words, each top word different from its bottom word, has a solution exactly when its hooked-square code, which is always two-sided, fails to be uniquely, multiset or set decipherable.

**Lemma (Moczurad).** Let $P$ be a list of [dominoes](../../post-correspondence-problem/domino.md) $(u_1, v_1), \dots, (u_k, v_k)$ over a finite alphabet with [nonempty words](../../post-correspondence-problem/nonempty-words.md) and $u_i \ne v_i$ for every $i$, and let $X(P)$ be its [hooked-square code](hooked-square-code-of-a-domino-list.md), catenated without merging. Then $X(P)$ is a two-sided code over $\{a\}$, and the following are equivalent:

1. $P$ has a [PCP solution](../../post-correspondence-problem/is-solution.md);
2. $X(P)$ is not uniquely decipherable;
3. $X(P)$ is not multiset decipherable;
4. $X(P)$ is not set decipherable.

Let $A$ be a finite alphabet. The map $P \mapsto X(P)$ on such lists over $A$ is computable: for codings $\langle \cdot \rangle$ of these lists and of codes by natural numbers that are computable in both directions, some function $F \colon \mathbb{N} \to \mathbb{N}$ computed by a [multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) on binary representations satisfies $F(\langle P \rangle) = \langle X(P) \rangle$ for every such $P$.

## Depends on

- [The hooked-square code of a list of dominoes](hooked-square-code-of-a-domino-list.md)
- [Directed figures and decipherable directed figure codes](directed-figures-and-decipherable-directed-figur.md)
- [PCP solution](../../post-correspondence-problem/is-solution.md)
- [Domino (Post correspondence problem)](../../post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../post-correspondence-problem/nonempty-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A solution of a list of dominoes gives two factorizations of one figure](solution-gives-two-factorizations.md)
- [Two factorizations of one figure give a solution of the list of dominoes](two-factorizations-give-a-solution.md)
- [Unique decipherability implies multiset, set and numerical decipherability](unique-implies-multiset-set-and-numeric.md)

## Sources

- W. Moczurad, "Decidability of multiset, set and numerically decipherable directed figure codes", *Discrete Mathematics and Theoretical Computer Science* 19(1), paper 11, 2017, doi:10.23638/DMTCS-19-1-11; read in arXiv:1604.02167v3: the proof of Theorem 4 in Section 4.2, namely its description of the proof as a reduction from the Post correspondence problem (p. 17), the observation that no open half-plane bounded by a line through the origin contains the translation vectors of all the figures (p. 19), Lemmas 1 and 2 (pp. 21–24) and the end of Theorem 4's proof for unique, multiset and set decipherability (p. 24), with Proposition 2 (p. 5).
