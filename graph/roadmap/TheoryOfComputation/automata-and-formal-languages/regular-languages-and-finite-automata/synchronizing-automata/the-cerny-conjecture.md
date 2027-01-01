# The Černý conjecture

The Černý conjecture is the following statement: for every $n \ge 1$, the [reset threshold](reset-threshold.md) of every
[synchronizing automaton](synchronizing-automata-and-reset-words.md) with $n$ states is at most $(n - 1)^2$. Equivalently, the
[Černý function](cerny-function.md) satisfies $C(n) = (n - 1)^2$ for every $n \ge 1$, as the
[Černý automata](the-cerny-automata.md) show that the bound would be tight.

## Depends on

- [Synchronizing automata and reset words](synchronizing-automata-and-reset-words.md)
- [Reset threshold](reset-threshold.md)
- [The Černý function](cerny-function.md)
- [The Černý automata reach reset threshold $(n-1)^2$](the-cerny-automata.md)

## Related topics

The bound holds for these classes of synchronizing automata:

- [Reset threshold of an automaton with a zero state](reset-threshold-with-a-zero-state.md)
- [Reset threshold of commutative automata](reset-threshold-of-commutative-automata.md)
- [Reset threshold of weakly acyclic automata](reset-threshold-of-weakly-acyclic-automata.md)
- [Automata in which every long word is a reset word](reset-words-of-definite-automata.md)
- [Reset threshold of automata with balanced transitions](reset-threshold-of-eulerian-automata.md)
- [A quadratic reset bound for aperiodic automata](aperiodic-reset-bound.md)

For all synchronizing automata the known bounds are cubic:
[Cubic upper bounds on the reset threshold](cubic-upper-bounds-on-reset-thresholds.md).

## What would settle it

A proof that every synchronizing automaton with $n$ states has a reset word of length at most $(n-1)^2$, or a synchronizing automaton whose
reset threshold exceeds this bound. Even an upper bound on $C(n)$ that is quadratic in $n$ is not known; the best known bounds are cubic.

## Status

The cited survey states the conjecture as neither confirmed nor refuted as of January 2026, records a claimed proof whose author later reported an error, and lists
the many classes of automata for which it has been proved; this page does not certify its present status.

## Sources

- M. V. Volkov, "List of results on the Černý conjecture and reset thresholds for synchronizing automata", arXiv:2508.15655v4, January 2026: Section 1.2 (the conjecture, its status and footnote 1) and Section 2 (classes of automata for which it holds).
