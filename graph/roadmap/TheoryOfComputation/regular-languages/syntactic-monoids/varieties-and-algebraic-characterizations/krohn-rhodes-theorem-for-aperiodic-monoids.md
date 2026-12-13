# Krohn–Rhodes theorem for aperiodic monoids

Every finite [aperiodic monoid](aperiodic-finite-monoids.md) $M$ divides a wreath product of copies of [the monoid $U_2$](krohn-rhodes-decomposition/the-monoid-u2.md), where $U_2 = \{1, a, b\}$ with $aa = ba = a$ and $ab = bb = b$. Here, as in the sources, a semigroup $S$ *divides* a semigroup $T$ when $S$ is a quotient of a subsemigroup of $T$, and the wreath product $S \circ T$ of two monoids $S$ and $T$ is the wreath product of semigroups of [Semidirect and wreath products of transformation semigroups](wreath-products-of-transformation-semigroups.md): the monoid of the wreath product $(S, S) \circ (T, T)$ of $S$ and $T$ acting on themselves by right multiplication. A wreath product of copies of $U_2$ is any monoid of the smallest class that contains $U_2$ and contains $S \circ T$ whenever it contains $S$ and $T$; the statement does not fix how the factors are bracketed.

## Expansion

This node is still to be broken down along the proof of Pin's lecture notes (Chapter XVIII, proof of Theorem 3.15), whose induction on $|M|$ uses:

- Proposition XVIII.3.13: for a finite aperiodic monoid $M$ and $S = M \setminus \{1\}$, either $M$ is monogenic, or $M$ is isomorphic to $\tilde U_n$ for some $n > 0$ (the monoid on $\{1, a_1, \dots, a_n\}$ with $a_i a_j = a_i$, Chapter II, Section 2.2, item (5)), or $S$ is the union of a proper left ideal and a proper subsemigroup;
- Proposition XVIII.3.14: a monoid that is the union of a left ideal $L$ and a submonoid $N$ divides $L^1 \circ \bar N$, where $\bar N$ is $N$ acting on itself by right multiplication with all constant maps adjoined;
- for the monogenic case, which is $\mathcal{R}$-trivial, Theorem XVIII.3.12 ($\mathcal{R}$-trivial monoids divide wreath products of copies of $U_1 = \{1, 0\}$), with $U_1$ a submonoid of $U_2$ (Diekert, Kufleitner and Steinberg, Section 2.4);
- for $\tilde U_n$, Corollary XVIII.3.8, from Propositions XVIII.3.6 and XVIII.3.7;
- Corollary XVIII.2.4 and Proposition XVIII.2.5, for division of wreath products and for adjoining an identity or the constant maps, and Propositions XVIII.3.6 and XVIII.2.2 for $U_3$ dividing $U_2 \circ U_2$ (the proof cites Proposition 3.6, which gives $U_3$ dividing $U_2 \times U_2$; Proposition 2.2 gives a direct product dividing the wreath product).

## Depends on

- [Aperiodic finite monoids](aperiodic-finite-monoids.md)
- [The monoid $U_2$](krohn-rhodes-decomposition/the-monoid-u2.md)
- [Semidirect and wreath products of transformation semigroups](wreath-products-of-transformation-semigroups.md)

## Sources

- J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 1, Springer, 1997, pp. 679–746, author's copy <https://www.irif.fr/~jep/PDF/HandBook.pdf>: Section 2.3 (division of semigroups), Section 6.3 (the definition of $U_2$ and Theorem 6.6, item (3), "Every aperiodic monoid divides a wreath product of copies of $U_2$").
- J.-É. Pin, *Mathematical Foundations of Automata Theory*, lecture notes, version of March 24, 2025, <https://www.irif.fr/~jep/PDF/MPRI/MPRI.pdf>: Chapter II, Section 3.3 (division), Chapter XVIII, Section 2 (the wreath product $S \circ T$ of semigroups as the semigroup of $(S^1, S) \circ (T^1, T)$, with $S^1 = S$ for a monoid $S$ by Chapter II, Section 1.1) and Theorem 3.15 with its proof ("A monoid is aperiodic if and only if it divides a wreath product of the form $U_2 \circ \cdots \circ U_2$"; the proof shows that every finite aperiodic monoid divides such a product).
- V. Diekert, M. Kufleitner and B. Steinberg, "The Krohn–Rhodes theorem and local divisors", *Fundamenta Informaticae* 116 (2012), 65–77, <https://doi.org/10.3233/FI-2012-669>, cited by the numbering of the authors' version arXiv:1111.1585v1, <https://arxiv.org/abs/1111.1585v1>: Section 2.4 ($U_1$ is a submonoid of $U_2$), for the expansion above.
