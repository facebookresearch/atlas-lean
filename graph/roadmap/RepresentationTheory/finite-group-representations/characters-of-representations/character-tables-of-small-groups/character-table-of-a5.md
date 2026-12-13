# Character table of the alternating group $A_5$

Let $A_5$ be the alternating group on $\{0, 1, 2, 3, 4\}$. Then $A_5$ has exactly five isomorphism classes of simple finite-dimensional complex representations. The identity, $(012)$, $(01)(23)$, $(01234)$ and $(02134)$ represent the five conjugacy classes of $A_5$, which have $1$, $20$, $15$, $12$ and $12$ elements, and the characters of the five isomorphism classes are exactly the five class functions whose values at these representatives are the rows of the following table:

|            | $\mathrm{id}$ | $(012)$ | $(01)(23)$ |        $(01234)$         |        $(02134)$         |
| ---------- | -------------- | ------- | ---------- | ------------------------ | ------------------------ |
| class size |      $1$       |  $20$   |    $15$    |           $12$           |           $12$           |
| $\chi_1$  |      $1$       |   $1$   |    $1$     |           $1$            |           $1$            |
| $\chi_2$  |      $3$       |   $0$   |    $-1$    | $\frac{1+\sqrt{5}}{2}$ | $\frac{1-\sqrt{5}}{2}$ |
| $\chi_3$  |      $3$       |   $0$   |    $-1$    | $\frac{1-\sqrt{5}}{2}$ | $\frac{1+\sqrt{5}}{2}$ |
| $\chi_4$  |      $4$       |   $1$   |    $0$     |           $-1$           |           $-1$           |
| $\chi_5$  |      $5$       |  $-1$   |    $1$     |           $0$            |           $0$            |

## Expansion

Statement prerequisites:

- [Alternating group on a finite set](../../../../GroupTheory/permutation-groups/symmetric-groups/alternating-group.md), for $A_5$
- [Isomorphism classes of simple representations](../../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/irr.md), for the isomorphism classes
- [Character of an isomorphism class](../../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/char-fun.md), for their characters
- [Conjugacy class](../../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/conj-class.md), for the conjugacy classes and their sizes
- [Class functions on a group](../../../../GroupTheory/characters-of-finite-groups/irreducible-characters-and-class-functions/is-class-function.md), for class functions

Proof prerequisites:

- [Number of irreducible characters](../../../../GroupTheory/characters-of-finite-groups/irreducible-characters-and-class-functions/card-irr-characters-eq-card-conj-classes.md), for the number of rows
- [Sum of squared degrees](../../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/sum-deg-sq.md), for the degrees, the values at the identity
- [Orthogonality of irreducible characters](../../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/char-inner-orth.md), to check or complete the rows

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, Example 3.15, pp. 41–42.
