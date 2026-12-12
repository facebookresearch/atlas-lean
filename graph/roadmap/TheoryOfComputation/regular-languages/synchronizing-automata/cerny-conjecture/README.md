# The Černý conjecture

The **Černý conjecture** asks whether every synchronizing complete deterministic automaton on $n\ge 1$ states has a reset word of length at most $(n-1)^2$. The alphabet is finite and nonempty and is not fixed in advance. There is no designated start state: the same word must send every state to a single common state.

## Idea

Synchronizing means that a common reset word exists; the conjecture asks how short one can always make it. The [Černý automata](../the-cerny-automata.md) show that the proposed bound cannot be decreased for $n\ge 2$. The [cubic upper bounds](../cubic-upper-bounds-on-reset-thresholds.md) apply to all synchronizing automata. The quadratic bounds below apply only to particular subclasses and do not settle the general conjecture.

## Statements

- [The quadratic reset-word conjecture](quadratic-reset-bound.md)
- [A quadratic reset bound for Eulerian automata](eulerian-reset-bound.md): a published special case.
- [A quadratic reset bound for aperiodic automata](aperiodic-reset-bound.md): a published special case.

## Sources

- M. V. Volkov, [*List of results on the Černý conjecture and reset thresholds for synchronizing automata*](https://arxiv.org/abs/2508.15655v4), arXiv:2508.15655v4, §1.2 and §2, items A6 and B2.
