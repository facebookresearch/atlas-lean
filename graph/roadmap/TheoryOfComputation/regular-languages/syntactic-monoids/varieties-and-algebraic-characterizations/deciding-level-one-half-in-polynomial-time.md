# Deciding level 1/2 in polynomial time

Let $A$ be a finite alphabet. Level $1/2$ of the [The Straubing–Thérien hierarchy is strict](the-straubing-therien-hierarchy-is-infinite.md) consists of the finite unions of languages of the form $A^*a_1A^*a_2 \cdots a_kA^*$, where $k \ge 0$ and the $a_i$ are letters of $A$; for $k = 0$ this product is $A^*$ itself. Given a complete deterministic automaton with $n$ states over $A$, one can decide in polynomial time whether the language of $A^*$ it accepts is of level $1/2$.

## Depends on

- [The Straubing–Thérien hierarchy is strict](the-straubing-therien-hierarchy-is-infinite.md)

## Proof depends on

- [Syntactic characterization of level 1/2](syntactic-characterization-of-level-one-half.md)

## Sources

- J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 1, Springer, 1997, pp. 679–746, author's copy <https://www.irif.fr/~jep/PDF/HandBook.pdf>: Section 7.1 (the polynomial closure, where the number of markers may be zero), and Section 8.1, Corollary 8.5.
