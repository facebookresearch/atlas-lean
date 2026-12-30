# Local semilattices suffice for local testability

Let $A$ be a finite alphabet and $L\subseteq A^+$ a language of nonempty words.
Let $S$ be its syntactic semigroup, the subsemigroup of the syntactic monoid
of $L$ consisting of classes of nonempty words. Suppose $S$ is finite and,
for every $e\in S$ with $e^2=e$, the local monoid $eSe=\{eye:y\in S\}$
is idempotent and commutative: $a^2=a$ and $ab=ba$ for all $a,b\in eSe$.
Then $L$ is [locally testable](../is-locally-testable.md). If $A$ is
empty, the only language in question is the empty language.

## Depends on

- [Locally testable languages](../is-locally-testable.md)
- [Syntactic monoid](../../syntactic-monoid/syntactic-monoid.md)
- [Semigroup](../../../../../GroupTheory/semigroups-and-monoids/monoid-structure-and-transport/semigroups/an-associative-binary-operation-on-a-set.md)

## Proof depends on

- [Syntactically equivalent words agree on membership](../../syntactic-monoid/syntactic-rel-mem-iff.md)

## Expansion

Proof prerequisites include Simon's theorem on graph congruences and the
finite-alphabet converse of the [finite-window consequence](../exists-window.md).
The cited chapter only attributes and outlines the proof. A proof source still
needs checking: J. A. Brzozowski and I. Simon, "Characterizations of locally testable events", *Discrete Mathematics* 4, 1973, and R. McNaughton, "Algebraic decision procedures for local testability", *Mathematical Systems Theory* 8, 1974.

## Sources

- J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 1, Springer, 1997, pp. 679–746: Section 5.3, Theorem 5.19, the attribution to Brzozowski and Simon and to McNaughton before it, and the definition of locally commutative semigroups in Section 4.1.
