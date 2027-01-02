# A solution of a list of dominoes gives two factorizations of one figure

If a list of dominoes has a solution, then some directed figure is a catenation of figures of the x-part of the list's hooked-square code and also a catenation of figures of its y-part, so the code is not set decipherable.

**Lemma (Moczurad).** Let $P$ be a list of [dominoes](../../post-correspondence-problem/domino.md) $(u_1, v_1), \dots, (u_k, v_k)$ over a finite alphabet with [nonempty words](../../post-correspondence-problem/nonempty-words.md) and $u_i \ne v_i$ for every $i$, and let $X(P) = X_x(P) \cup X_y(P)$ be its [hooked-square code](hooked-square-code-of-a-domino-list.md), with its x-part $X_x(P)$ and its y-part $X_y(P)$. If $P$ has a [PCP solution](../../post-correspondence-problem/is-solution.md), then there are figures $f_1, \dots, f_m \in X_x(P)$ and $g_1, \dots, g_n \in X_y(P)$, with $m, n \ge 1$, such that the catenations $f_1 \circ \cdots \circ f_m$ and $g_1 \circ \cdots \circ g_n$, without merging, are both defined and are equal (up to translation). In particular $X(P)$ is not a set decipherable code.

## Depends on

- [The hooked-square code of a list of dominoes](hooked-square-code-of-a-domino-list.md)
- [Directed figures and decipherable directed figure codes](directed-figures-and-decipherable-directed-figur.md)
- [PCP solution](../../post-correspondence-problem/is-solution.md)
- [Domino (Post correspondence problem)](../../post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../post-correspondence-problem/nonempty-words.md)

## Proof depends on

- [Catenation of directed hooked squares](catenation-of-directed-hooked-squares.md)

## Sources

- W. Moczurad, "Decidability of multiset, set and numerically decipherable directed figure codes", *Discrete Mathematics and Theoretical Computer Science* 19(1), paper 11, 2017, doi:10.23638/DMTCS-19-1-11; read in arXiv:1604.02167v3: Lemma 1 with its proof (Section 4.2, pp. 21–22) and Example 7 with Figs. 10 and 11 (pp. 22–23); those two figures put the hook $x_i$ of a middle figure under its last square, while the hooked-square code, like Fig. 8 and the text of the proof, puts it under the first square. The source asks for solutions with $n \ge 2$.
