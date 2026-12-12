# Final-state deterministic one-counter automata

A real-time deterministic one-counter automaton has a finite set $Q$ of states,
an initial state $q_0\in Q$, accepting states $F\subseteq Q$, a finite nonempty
input alphabet $\Sigma$, and a nonnegative integer counter starting at zero.
From state $q$, the
next letter and the test “counter zero or positive” determine at most one
transition: a new state and an update in $\{-1,0,+1\}$. A decrement is not
enabled at zero. Each transition consumes its input letter.

A word is accepted if its run from $(q_0,0)$ consumes the entire word and ends
in a state of $F$, **at any counter value**.

## Depends on

This node has no prerequisites.

## Proof depends on

No additional proof prerequisites.

## Sources

- Keya Prakash and K. S. Thejaswini, [“On History-Deterministic One-Counter Nets”](https://doi.org/10.1007/978-3-031-30829-1_11), FoSSaCS 2023, §2, pp. 220–222 (real-time systems, deterministic one-counter automata, runs and acceptance).
