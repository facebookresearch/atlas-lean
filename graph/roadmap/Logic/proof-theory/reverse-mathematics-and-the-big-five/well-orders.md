# Countable well-orderings

In second-order arithmetic a countable linear order is given by two sets: a domain
$A\subseteq\mathbb N$ and a relation $<_A\,\subseteq A\times A$ coded by pairs.
The relation is transitive and for each $a,b\in A$ exactly one of $a=b$, $a<_A b$,
$b<_A a$ holds. It is a **well-ordering** when there is no coded function
$f:\mathbb N\to A$ with $f(n+1)<_A f(n)$ for every $n$. The domain may be finite or
empty. The exclusion of descending sequences quantifies over the set sort, not over
functions outside the structure.

Two such well-orderings are *comparable* if they are isomorphic or one is isomorphic to
a proper initial segment of the other. The latter segment consists of the elements below
some element of the other order. An isomorphism is a coded bijection preserving and
reflecting the strict orders.

## Depends on

- [Pairs, functions and finite sequences](sequence-codes.md)
- [Structures and satisfaction in second-order arithmetic](models.md)

## Proof depends on

None.

## Sources

- S. G. Simpson, [*Subsystems of Second Order Arithmetic*](https://sgslogic.net/t20/sosoa/chapter1.pdf),
  2nd ed., Perspectives in Logic, author’s text of 7 February 2006, §I.4, p. 10,
  Definition I.6.1, Definition I.11.1 and Theorem I.11.5(1).
