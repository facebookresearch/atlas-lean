# Syntactic characterization of level 1/2

Let $A$ be a finite alphabet and let $L$ be a recognizable language of $A^*$, so that its [syntactic monoid](../syntactic-monoid/syntactic-monoid.md) $M(L)$ is finite. Write $\eta \colon A^* \to M(L)$ for the syntactic morphism of $L$ and carry $M(L)$ with the syntactic order of $L$: $\eta(u) \le \eta(v)$ holds exactly when, for all words $p$ and $q$, $pvq \in L$ implies $puq \in L$. Then $L$ is of level $1/2$ of the [Straubing–Thérien hierarchy](the-straubing-therien-hierarchy-is-infinite.md) if and only if its ordered syntactic monoid satisfies the identity $x \le 1$, that is, $\eta(u) \le 1$ for every word $u$.

## Depends on

- [The Straubing–Thérien hierarchy is strict](the-straubing-therien-hierarchy-is-infinite.md)
- [Syntactic monoid](../syntactic-monoid/syntactic-monoid.md)

## Sources

- J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 1, Springer, 1997, pp. 679–746, author's copy <https://www.irif.fr/~jep/PDF/HandBook.pdf>: Section 3.2 (the syntactic order and the syntactic morphism), and Section 8.1, Proposition 8.4.
