# The quadratic reset-word conjecture

Let $n\ge 1$ be an integer. Consider complete deterministic automata with a state set $Q$ of cardinality $n$, any finite nonempty alphabet $\Sigma$, and a transition function $Q\times\Sigma\to Q$. A reset word is a finite word over $\Sigma$ that sends every state to one common state. The empty word is allowed. The **Černý conjecture** asks whether, whenever such an automaton has a reset word, it has one of length at most $(n-1)^2$. In terms of its reset threshold $\mathrm{rt}(A)$, this is the assertion

$$
\mathrm{rt}(A)\le (n-1)^2
$$

for every such synchronizing automaton $A$. Equivalently, the maximum reset threshold $C(n)$ equals $(n-1)^2$: the [Černý automata](../the-cerny-automata.md) attain that length for $n\ge 2$, and [the one-state maximum](../cerny-function-one.md) is zero.

## Depends on

- [Synchronizing automata and reset words](../synchronizing-automata-and-reset-words.md)
- [Reset threshold](../reset-threshold.md)
- [Černý function](../cerny-function.md)
- [Černý automata attain the proposed bound for $n\ge 2$](../the-cerny-automata.md)
- [The Černý function on one state](../cerny-function-one.md)

## What would settle it

A proof must establish the bound for every synchronizing automaton in the stated class. A counterexample is one such automaton whose shortest reset word exceeds the proposed bound. The [known cubic bounds](../cubic-upper-bounds-on-reset-thresholds.md) and the published special cases for [Eulerian](eulerian-reset-bound.md) and [aperiodic](aperiodic-reset-bound.md) automata do not settle this question.

## Status

Volkov's survey records the conjecture as neither confirmed nor refuted as of 14 January 2026 (§1.2). The same section records that even a general quadratic upper bound was not known as of September 2025. Its footnote 1 reports that the author of a claimed general proof later found an error.

## Sources

- M. V. Volkov, [*List of results on the Černý conjecture and reset thresholds for synchronizing automata*](https://arxiv.org/abs/2508.15655v4), arXiv:2508.15655v4, §§1.1–1.2: complete deterministic automata, the conjecture and its two formulations, and dated status.
