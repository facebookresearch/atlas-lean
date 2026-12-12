# Synchronizing automata and reset words

Let $\mathcal{A}=\langle Q,\Sigma,\delta\rangle$ be a complete deterministic finite automaton: the state set $Q$ and alphabet $\Sigma$ are finite and nonempty, and $\delta:Q\times\Sigma\to Q$ is the transition function. Write $q\cdot w$ for the state reached from $q$ by reading $w\in\Sigma^*$, allowing the empty word.

A word $w$ is a **reset word** (or synchronizing word) if there is a state $s\in Q$ with $q\cdot w=s$ for every $q\in Q$. The automaton is **synchronizing** if it has a reset word. No start state or accepting states enter this definition.

## Sources

- M. V. Volkov, [*List of results on the Černý conjecture and reset thresholds for synchronizing automata*](https://arxiv.org/abs/2508.15655v4), arXiv:2508.15655v4, January 2026, §§1.1–1.2: complete deterministic finite automata, word action, and reset words.
