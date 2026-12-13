# Syntactic characterization of level 3/2

Let $A$ be a finite alphabet and let $L$ be a recognizable language of $A^*$, so that its [syntactic monoid](../syntactic-monoid/syntactic-monoid.md) $M(L)$ is finite. The *content* $c(u)$ of a word $u$ is the set of letters of $A$ occurring in $u$. In a finite monoid, $x^\omega$ denotes the unique idempotent power of $x$. Write $\eta \colon A^* \to M(L)$ for the syntactic morphism of $L$ and carry $M(L)$ with the syntactic order of $L$: $\eta(u) \le \eta(v)$ holds exactly when, for all words $p$ and $q$, $pvq \in L$ implies $puq \in L$. Then $L$ is of level $3/2$ of the [Straubing–Thérien hierarchy](the-straubing-therien-hierarchy-is-infinite.md) if and only if its ordered syntactic monoid satisfies the identity $x^\omega y x^\omega \le x^\omega$, that is, if and only if $\eta(u)^\omega \eta(v) \eta(u)^\omega \le \eta(u)^\omega$ holds for all words $u$ and $v$ of $A^*$ with $c(u) = c(v)$.

## Depends on

- [The Straubing–Thérien hierarchy is strict](the-straubing-therien-hierarchy-is-infinite.md)
- [Syntactic monoid](../syntactic-monoid/syntactic-monoid.md)

## Sources

- J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 1, Springer, 1997, pp. 679–746, author's copy <https://www.irif.fr/~jep/PDF/HandBook.pdf>: Section 2.7, Proposition 2.1 (the unique idempotent power $x^\omega$), Section 3.2 (the syntactic order and the syntactic morphism), Section 4 (the content of a word), and Section 8.1, Theorem 8.9.
