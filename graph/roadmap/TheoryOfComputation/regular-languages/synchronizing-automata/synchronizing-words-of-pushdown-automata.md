# Synchronizing words of real-time deterministic pushdown automata

A word synchronizes a real-time deterministic pushdown automaton if, read from every state with only the bottom symbol on the stack, it leads to one common state, as a [reset word](synchronizing-automata-and-reset-words.md) does for a finite automaton; the empty, same and arbitrary stack models add a condition on the stacks left at the end, or none.

**Definition.** Let $M = (Q, \Sigma, \Gamma, \delta, q_0, \bot, F)$ be a [real-time deterministic pushdown automaton](real-time-deterministic-pushdown-automata.md). The initial and final states play no role here, and $M$ is also written $(Q, \Sigma, \Gamma, \delta, \bot)$. A word $w \in \Sigma^*$, the empty word included, *synchronizes* $M$ if there is a state $\hat q \in Q$ such that for every $q \in Q$ the run of $w$ starting in $q$ exists and ends in $\hat q$:

$$
(q, \bot) \xrightarrow{w} (\hat q, \upsilon_q) \quad \text{for some } \upsilon_q \in \Gamma^*.
$$

It synchronizes $M$

- in the *empty stack model* if $\upsilon_q = \bot$ for every $q \in Q$, so that only the bottom symbol is left on each stack;
- in the *same stack model* if $\upsilon_q = \upsilon_{q'}$ for all $q, q' \in Q$;
- in the *arbitrary stack model* with no condition on the $\upsilon_q$.

The problem Sync-DPDA-Empty asks, given a DPDA $M = (Q, \Sigma, \Gamma, \delta, \bot)$, whether some word synchronizes $M$ in the empty stack model. Sync-DPDA-Same and Sync-DPDA-Arb ask the same question in the same stack and the arbitrary stack models, and Sync-DCA-Empty, Sync-DCA-Same and Sync-DCA-Arb ask it, in the three models, of a given deterministic one-counter automaton.

## Depends on

- [Real-time deterministic pushdown and one-counter automata](real-time-deterministic-pushdown-automata.md)

## Sources

- H. Fernau, P. Wolf and T. Yamakami, "Synchronizing deterministic push-down automata can be really hard", *Information and Computation* 295, 2023, article 105089, doi:[10.1016/j.ic.2023.105089](https://doi.org/10.1016/j.ic.2023.105089); read as arXiv:2005.01381v3, whose numbering is used here: Section 2, the three stack models (pp. 3–4) and Definition 1 with the paragraph after it (p. 4).
