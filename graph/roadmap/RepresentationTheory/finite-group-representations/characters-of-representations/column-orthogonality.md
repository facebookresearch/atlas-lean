# Second orthogonality relation for characters

Let $G$ be a finite group, and for each isomorphism class $c$ of simple finite-dimensional complex representations of $G$ let $\chi_c$ be its character. Let $g, h \in G$, and let $Z_g = \{x \in G : xg = gx\}$ be the centralizer of $g$. Then, summing over all such classes $c$,

$$
\sum_c \chi_c(g)\, \overline{\chi_c(h)} =
\begin{cases} |Z_g| & \text{if } g \text{ and } h \text{ are conjugate in } G, \\ 0 & \text{otherwise.} \end{cases}
$$

For $h = 1$ and $g \ne 1$ this is [Column orthogonality at the identity](../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/regular-character-vanishes.md).

## Depends on

- [Isomorphism classes of simple representations](../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/irr.md), for the classes $c$
- [Character of an isomorphism class](../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/char-fun.md), for $\chi_c$
- [Centralizer of a subset of a group](../../../GroupTheory/conjugacy-classes/conjugation-and-the-class-equation/centralizer.md), for $Z_g$

## Proof depends on

- [Orthogonality of irreducible characters](../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/char-inner-orth.md), for the orthonormality of the rows of the character table
- [Character values at inverses are complex conjugates](char-inv-eq-conj.md), to pass between $\chi_c(g^{-1})$ and $\overline{\chi_c(g)}$
- [Number of irreducible characters](../../../GroupTheory/characters-of-finite-groups/irreducible-characters-and-class-functions/card-irr-characters-eq-card-conj-classes.md), so that the rescaled character table is a square, hence unitary, matrix
- [Class size times centralizer order](../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/conj-class-card-mul-centralizer-card.md), for the size $|G|/|Z_g|$ of the conjugacy class of $g$

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, <https://arxiv.org/abs/0901.0827v5>, Theorem 3.9 and the remark after its proof, p. 38.
