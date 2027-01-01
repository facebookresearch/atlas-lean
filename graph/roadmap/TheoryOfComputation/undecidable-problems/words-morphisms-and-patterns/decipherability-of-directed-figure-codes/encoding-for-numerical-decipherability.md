# A hooked-square encoding of the Post correspondence problem for numerical decipherability

Lists of dominoes can be encoded by two-sided codes over a one-letter alphabet that are numerically decipherable exactly when the list has no solution.

**Lemma (Moczurad).** Let $A$ be a finite alphabet. There is a map $P \mapsto X'(P)$ that assigns to every list $P$ of [dominoes](../../post-correspondence-problem/domino.md) $(u_1, v_1), \dots, (u_k, v_k)$ over $A$ with [nonempty words](../../post-correspondence-problem/nonempty-words.md) and $u_i \ne v_i$ for every $i$ a two-sided code $X'(P)$ of [directed figures](directed-figures-and-decipherable-directed-figur.md) over $\{a\}$ such that, with catenation without merging, $P$ has a [PCP solution](../../post-correspondence-problem/is-solution.md) if and only if $X'(P)$ is not numerically decipherable, and such that the map is computable: for codings $\langle \cdot \rangle$ of these lists and of codes by natural numbers that are computable in both directions, some function $F \colon \mathbb{N} \to \mathbb{N}$ computed by a [multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) on binary representations satisfies $F(\langle P \rangle) = \langle X'(P) \rangle$ for every such $P$.

## Depends on

- [Directed figures and decipherable directed figure codes](directed-figures-and-decipherable-directed-figur.md)
- [Domino (Post correspondence problem)](../../post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../post-correspondence-problem/nonempty-words.md)
- [PCP solution](../../post-correspondence-problem/is-solution.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The hooked-square code of a list of dominoes](hooked-square-code-of-a-domino-list.md)
- [Catenation of directed hooked squares](catenation-of-directed-hooked-squares.md)

## Expansion

A good expansion defines, for every kind of directed hooked square in the [hooked-square code](hooked-square-code-of-a-domino-list.md), the replacement $5 \times 5$ block of 25 directed hooked squares used by the source for numerical decipherability (p. 24): its outer hooks are those of the replaced square on each side, and its inner hooks are new symbols $q, q_1, \dots, q_{24}$ for each replaced square ($p$, $p_i$ in the source), with $q_1, \dots, q_{24}$ forming a path from the middle of the side where the replaced square starts to the middle of the side where it ends. It states the modified code as a definition, with the blocks of the x-part joined into single figures and the squares of the blocks of the y-part as separate figures. It gives the analogues of the two lemmas of the hooked-square encoding: a solution gives two factorizations of one figure with different numbers of figures, and a figure with two factorizations gives a solution. The source draws the blocks only for squares going from west to east (Fig. 12, p. 25) and from north to east (Fig. 13, p. 26), and says that the other kinds of squares are handled in a similar way.

## Sources

- W. Moczurad, "Decidability of multiset, set and numerically decipherable directed figure codes", *Discrete Mathematics and Theoretical Computer Science* 19(1), paper 11, 2017, doi:10.23638/DMTCS-19-1-11; read in arXiv:1604.02167v3: the statement that the proof of Theorem 4 is a reduction from the Post correspondence problem (p. 17), and the end of that proof (Section 4.2, p. 24), with the replacement figures of Figs. 12 and 13 (pp. 25–26).
