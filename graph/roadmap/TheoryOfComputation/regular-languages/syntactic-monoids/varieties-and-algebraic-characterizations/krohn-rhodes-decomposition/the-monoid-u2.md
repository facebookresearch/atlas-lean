# The monoid $U_2$

$U_2 = \{1, a, b\}$ is the monoid with identity $1$ and the multiplication $aa = ba = a$ and $ab = bb = b$. Thus $xy = y$ for all $x, y \in \{a, b\}$: $U_2$ is the two-element right zero semigroup $\{a, b\}$ with an identity adjoined, and each of its three elements is idempotent.

$U_2$ acts on the right of the set $\{a, b\}$: $1$ acts as the identity map, and $a$ and $b$ act as the constant maps onto $a$ and onto $b$, so that $x \cdot a = a$ and $x \cdot b = b$ for $x \in \{a, b\}$. This action is faithful, and the resulting [transformation monoid](transformation-monoids-and-strong-division.md) is written $(\{a, b\}, U_2)$.

## Depends on

- [Transformation monoids, wreath products and strong division](transformation-monoids-and-strong-division.md)

## Sources

- J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 1, Springer, 1997, pp. 679–746, author's copy <https://www.irif.fr/~jep/PDF/HandBook.pdf>: Section 6.3, the definition of $U_2$ before Theorem 6.6.
- J.-É. Pin, *Mathematical Foundations of Automata Theory*, lecture notes, version of March 24, 2025, <https://www.irif.fr/~jep/PDF/MPRI/MPRI.pdf>: Chapter II, Section 2.2, item (4) (the monoids $U_n$, with $a_i a_j = a_j$).
- V. Diekert, M. Kufleitner and B. Steinberg, "The Krohn–Rhodes theorem and local divisors", *Fundamenta Informaticae* 116 (2012), 65–77, <https://doi.org/10.3233/FI-2012-669>, cited by the numbering of the authors' version arXiv:1111.1585v1, <https://arxiv.org/abs/1111.1585v1>: Section 2.4 ($U_n$ as the $n$-element right zero semigroup with an external identity, and the faithful transformation monoid of the constant maps and the identity) and Theorem 4.1 (the factor $(\{a, b\}, U_2)$); the introduction describes $U_2$ as a three-element monoid all of whose elements are idempotents.
