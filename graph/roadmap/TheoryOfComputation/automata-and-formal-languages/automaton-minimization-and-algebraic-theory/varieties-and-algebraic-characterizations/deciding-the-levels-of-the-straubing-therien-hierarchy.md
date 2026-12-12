# Deciding the levels of the Straubing–Thérien hierarchy

Let $A$ be a finite alphabet. The [Straubing–Thérien hierarchy](the-straubing-therien-hierarchy-is-infinite.md) classifies the star-free languages of $A^*$ by half-integer levels. The main question the cited chapter poses about this hierarchy is the decidability of each level: given a level $n$ or $n + 1/2$ and a recognizable language $L$ of $A^*$, decide whether $L$ is of that level. The language may be given by a finite automaton, by a finite recognizing monoid together with a map from the alphabet to the monoid and an accepting subset of the monoid, or by a rational expression, since there are standard algorithms to pass from one of these representations to another.

The chapter answers the question for the first four levels:

- level $0$: [a language is of level 0 exactly when its syntactic monoid is trivial](level-zero-has-a-trivial-syntactic-monoid.md), and testing whether the language of a deterministic $n$-state automaton is empty or equal to $A^*$ is polynomial;
- level $1/2$: [decidable in polynomial time](deciding-level-one-half-in-polynomial-time.md), through [its syntactic characterization](syntactic-characterization-of-level-one-half.md);
- level $1$: decidable in polynomial time, through [Simon's theorem](simon-s-theorem-on-piecewise-testable-languages.md), which also states that test;
- level $3/2$: [decidable in time polynomial in $2^{|A|}n$](deciding-level-three-halves.md).

For level $2$ the chapter gives the characterization that [a language is of level 2 exactly when its syntactic monoid lies in $\mathbf{PJ}$](level-two-and-power-monoids-of-j-trivial-monoids.md), and states that no algorithm is known to decide whether a finite monoid divides the power monoid of a $\mathcal{J}$-trivial monoid.

## Status

The cited chapter, published in 1997, states that the decidability of level $2$ is open; in particular that chapter does not settle the main question for every level. This page records that source's status and does not certify the present status of any level.

## Depends on

- [The Straubing–Thérien hierarchy is strict](the-straubing-therien-hierarchy-is-infinite.md)

## Sources

- J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 1, Springer, 1997, pp. 679–746 (not read; unverified): Section 8 (the main question and the representations of a recognizable language), Section 8.1 (the levels up to 3/2), and the discussion after Theorem 8.12 (level 2 open).
