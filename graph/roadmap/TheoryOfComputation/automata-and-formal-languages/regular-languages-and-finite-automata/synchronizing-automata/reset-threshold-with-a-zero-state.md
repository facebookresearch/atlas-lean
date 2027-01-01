# Reset threshold of an automaton with a zero state

Let $\mathcal{A}$ be a total deterministic automaton with a set $Q$ of $n \ge 1$ states and with a **zero state**
$0 \in Q$, one with $0 \cdot a = 0$ for every letter $a$. If $\mathcal{A}$ is
[synchronizing](synchronizing-automata-and-reset-words.md), then it has a reset word of length at most

$$
\frac{n(n-1)}{2} .
$$

In particular its [reset threshold](reset-threshold.md) is at most $(n-1)^2$, as
[The Černý conjecture](the-cerny-conjecture.md) asserts for all synchronizing automata.

An automaton with a zero state is synchronizing if and only if $0$ can be reached from every state.

## Expansion

A good expansion credits the known bound to a source with its exact location, and adds a page with automata
that attain it.

## Depends on

- [Synchronizing automata and reset words](synchronizing-automata-and-reset-words.md)
- [Reset threshold](reset-threshold.md)

## Sources

- The result is derived here. M. V. Volkov, "List of results on the Černý conjecture and reset thresholds for
  synchronizing automata", arXiv:2508.15655v4, January 2026, <https://arxiv.org/abs/2508.15655v4>, Section 2, lists
  classes of automata for which the conjecture is known (not read; unverified).
