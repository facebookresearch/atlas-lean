# Necessary identities for local testability

Let $A$ be a finite alphabet and $L\subseteq A^+$ a language of nonempty words.
Write $S(L)$ for the subsemigroup of the syntactic monoid of $L$ consisting of
classes of nonempty words. If $L$ is [locally testable](../is-locally-testable.md),
then $S(L)$ is finite and, for all $x,y,z\in S(L)$, it satisfies the identities
$x^\omega y x^\omega z x^\omega = x^\omega z x^\omega y x^\omega$ and
$x^\omega y x^\omega y x^\omega = x^\omega y x^\omega$.
Here $x^\omega$ denotes the unique idempotent among the positive powers of $x$.
For the empty alphabet $S(L)$ is empty and both identities are vacuous.

## Depends on

- [Locally testable languages](../is-locally-testable.md)
- [Syntactic monoid](../../syntactic-monoid/syntactic-monoid.md)
- [Semigroup](../../../../../GroupTheory/semigroups-and-monoids/monoid-structure-and-transport/semigroups/an-associative-binary-operation-on-a-set.md)

## Proof depends on

- [Finite-window consequence of local testability](../exists-window.md)
- [Syntactic equivalence](../../syntactic-monoid/syntactic-rel.md)

## Expansion

The missing results concern the finite index of window agreement over a finite
alphabet and its compatibility with two-sided word contexts. The algebraic
prerequisites for a finite semigroup $S$ are the existence of a unique
idempotent among the positive powers of each element and the equivalence of
the two identities with idempotence and commutativity of every local monoid
$eSe$ for $e\in S$ with $e^2=e$.

## Sources

- J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 1, Springer, 1997, pp. 679–746: Section 5.3, Theorem 5.19, the attribution to Brzozowski and Simon and to McNaughton before it, and the definition of locally commutative semigroups in Section 4.1.
