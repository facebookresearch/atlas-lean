# Reset threshold of commutative automata

Let $\mathcal{A}$ be a total deterministic automaton with a set $Q$ of $n \ge 1$ states whose letters commute:
$q \cdot ab = q \cdot ba$ for all states $q$ and letters $a, b$. If $\mathcal{A}$ is
[synchronizing](synchronizing-automata-and-reset-words.md), then its
[reset threshold](reset-threshold.md) is at most $n - 1$.

The bound is attained for every $n$ by the automaton with states $0, 1, \dots, n-1$ and one letter $a$ with
$i \cdot a = \max(i - 1, 0)$.

## Expansion

Two other classes with the bound $n - 1$ have their own pages: [weakly acyclic automata](reset-threshold-of-weakly-acyclic-automata.md) and
[automata in which every long word is a reset word](reset-words-of-definite-automata.md). A good expansion credits the known bound for commutative
automata to a source with its exact location, and treats the larger classes of automata for which a linear bound is known, each with its source.

## Depends on

- [Synchronizing automata and reset words](synchronizing-automata-and-reset-words.md)
- [Reset threshold](reset-threshold.md)

## Sources

- The result is derived here. M. V. Volkov, "List of results on the Černý conjecture and reset thresholds for
  synchronizing automata", arXiv:2508.15655v4, January 2026, <https://arxiv.org/abs/2508.15655v4>, Section 2, lists
  classes of automata for which the Černý conjecture is known (not read; unverified).
