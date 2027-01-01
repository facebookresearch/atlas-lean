# Reset threshold of weakly acyclic automata

Let $\mathcal{A}$ be a total deterministic automaton with a set $Q$ of $n \ge 1$ states. Call $\mathcal{A}$ **weakly acyclic** if
its only cycles are loops: there are no two distinct states $p, q$ and words $u, v$ with $p \cdot u = q$ and $q \cdot v = p$. A
**sink** is a state $q$ with $q \cdot a = q$ for every letter $a$.

A weakly acyclic automaton has at least one sink. It is [synchronizing](synchronizing-automata-and-reset-words.md) if and only if it
has exactly one sink, and in that case its [reset threshold](reset-threshold.md) is at most $n - 1$.

The bound is attained for every $n$ by the automaton with states $0, 1, \dots, n-1$ and one letter $a$ with
$i \cdot a = \max(i - 1, 0)$.

## Depends on

- [Synchronizing automata and reset words](synchronizing-automata-and-reset-words.md)
- [Reset threshold](reset-threshold.md)

## Proof depends on

- [A reset word sends every state to one common state](is-sync-trace-iff-exists-forall-mtr-eq.md)
- [Counting through a map that is injective on a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card-le-card-of-inj-on.md)
- [Cardinality after inserting a new element](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card-insert-of-not-mem.md), together with the previous item: a proper subset of a finite set has fewer elements

## Expansion

Compare the statement with the article by A. Ryzhikov cited below and with the classes of automata listed in Section 2 of the survey by
M. V. Volkov cited on the page on [the Černý conjecture](the-cerny-conjecture.md). Then credit the known bound with its exact location.

## Related topics

- [Reset threshold of an automaton with a zero state](reset-threshold-with-a-zero-state.md): a zero state is a sink, but the automaton
  need not be weakly acyclic there, and the bound is quadratic.
- [Reset threshold of commutative automata](reset-threshold-of-commutative-automata.md)

## Sources

- A. Ryzhikov, *Synchronization problems in automata without non-trivial cycles*, Theoretical Computer Science 787 (2019), 77–88 (not
  read; unverified): background, for the class of weakly acyclic automata and its name.
- The statement in this form and its proof are derived here.
