# Second orthogonality relation for characters

Let $G$ be a finite group, and for each isomorphism class $c$ of simple finite-dimensional complex representations of $G$ let $\chi_c$ be its character. Let $g, h \in G$, and let $Z_g = \{x \in G : xg = gx\}$ be the centralizer of $g$. Then, summing over all such classes $c$,

$$
\sum_c \chi_c(g)\, \overline{\chi_c(h)} =
\begin{cases} |Z_g| & \text{if } g \text{ and } h \text{ are conjugate in } G, \\ 0 & \text{otherwise.} \end{cases}
$$

For $h = 1$ and $g \ne 1$ this is [Column orthogonality at the identity](../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/regular-character-vanishes.md).

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, Theorem 3.9 and the remark after its proof, p. 38.
