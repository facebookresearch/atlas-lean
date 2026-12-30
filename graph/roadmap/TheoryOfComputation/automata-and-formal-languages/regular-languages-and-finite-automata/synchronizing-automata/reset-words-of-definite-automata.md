# Automata in which every long word is a reset word

Let $\mathcal{A}$ be a total deterministic automaton with a set $Q$ of $n \ge 1$ states and a nonempty alphabet. Suppose that there is
an integer $k \ge 0$ such that every word of length $k$ is a [reset word](synchronizing-automata-and-reset-words.md). Such an
automaton is called **definite**: the state after a run of length at least $k$ is determined by the last $k$ letters.

Then every word of length at least $n - 1$ is a reset word. In particular the [reset threshold](reset-threshold.md) of $\mathcal{A}$
is at most $n - 1$.

The bound is attained for every $n$ by the automaton with states $0, 1, \dots, n-1$ and one letter $a$ with
$i \cdot a = \max(i - 1, 0)$.

## Depends on

- [Synchronizing automata and reset words](synchronizing-automata-and-reset-words.md)
- [Reset threshold](reset-threshold.md)

## Proof depends on

- [Recognizing the partition into singletons by its number of blocks](../../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/eq-bot-iff-card-parts-eq-card.md)
- [Recognizing the one-block partition](../../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/eq-top-iff-card-parts-eq-one.md)
- [Counting through a map that is injective on a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card-le-card-of-inj-on.md)
- [Cardinality after inserting a new element](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card-insert-of-not-mem.md), together with the previous item: a strictly coarser partition has fewer blocks

## Expansion

Compare the statement with the article by M. Perles, M. O. Rabin and E. Shamir cited below, and credit the known bound with its exact
location.

## Related topics

- [Reset threshold of weakly acyclic automata](reset-threshold-of-weakly-acyclic-automata.md)
- [Definite languages](../../../undecidable-problems/extended-finite-automata/regular-separability-of-one-counter-automata/definite-languages.md),
  where the word definite refers to tests on prefixes, not to the last letters.

## Sources

- M. Perles, M. O. Rabin and E. Shamir, *The theory of definite automata*, IEEE Transactions on Electronic Computers EC-12 (1963),
  233–243 (not read; unverified): background, for the class of definite automata and its name.
- The statement in this form and its proof are derived here.
