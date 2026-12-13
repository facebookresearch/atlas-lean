# Character table of the alternating group $A_4$

Let $A_4$ be the alternating group on $\{1, 2, 3, 4\}$, realized as the alternating group on $\mathrm{Fin}\,4$ with $0$ read as $4$, and $\varepsilon = e^{2\pi i/3}$. Then $A_4$ has exactly four isomorphism classes of simple finite-dimensional complex representations. The identity, $(123)$, $(132)$ and $(12)(34)$ represent the four conjugacy classes of $A_4$, which have $1$, $4$, $4$ and $3$ elements, and the characters of the four isomorphism classes are exactly the four class functions whose values at these representatives are the rows of the following table:

|            | $\mathrm{id}$ |     $(123)$      |     $(132)$      | $(12)(34)$ |
| ---------- | -------------- | ---------------- | ---------------- | ---------- |
| class size |      $1$       |       $4$        |       $4$        |    $3$     |
| $\chi_1$  |      $1$       |       $1$        |       $1$        |    $1$     |
| $\chi_2$  |      $1$       |  $\varepsilon$  | $\varepsilon^2$ |    $1$     |
| $\chi_3$  |      $1$       | $\varepsilon^2$ |  $\varepsilon$  |    $1$     |
| $\chi_4$  |      $3$       |       $0$        |       $0$        |    $-1$    |

## Expansion

Statement prerequisites:

- [Alternating group on a finite set](../../../../GroupTheory/permutation-groups/symmetric-groups/alternating-group.md), for $A_4$
- [Isomorphism classes of simple representations](../../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/irr.md), for the isomorphism classes
- [Character of an isomorphism class](../../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/char-fun.md), for their characters
- [Conjugacy class](../../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/conj-class.md), for the conjugacy classes and their sizes
- [Class functions on a group](../../../../GroupTheory/characters-of-finite-groups/irreducible-characters-and-class-functions/is-class-function.md), for class functions

Proof prerequisites:

- [Number of irreducible characters](../../../../GroupTheory/characters-of-finite-groups/irreducible-characters-and-class-functions/card-irr-characters-eq-card-conj-classes.md), for the number of rows
- [Sum of squared degrees](../../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/sum-deg-sq.md), for the degrees, the values at the identity
- [Orthogonality of irreducible characters](../../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/char-inner-orth.md), to check or complete the rows

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, §3.8, pp. 40–41.
