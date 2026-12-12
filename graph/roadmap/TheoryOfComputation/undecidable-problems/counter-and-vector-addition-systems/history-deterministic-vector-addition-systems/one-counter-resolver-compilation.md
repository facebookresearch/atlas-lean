# Compiling a one-counter resolver into a deterministic automaton

Construct a language-equivalent real-time deterministic one-counter automaton
with zero tests from an $\varepsilon$-free history-deterministic one-counter
net. Account for the doubly exponential upper bound **in the size of the
unary input net**: each transition changes its counter by $-1$, $0$, or $+1$.
Both machines start with counter zero and accept by final control state at
any counter value. This compilation is for a net without silent moves.

## Depends on

- [History-deterministic VASS and their acceptance semantics](history-deterministic-vector-addition-systems.md)
- [Final-state deterministic one-counter automata](final-state-deterministic-one-counter-automata.md)

## Proof depends on

No additional proof prerequisites.

## Sources

- Keya Prakash and K. S. Thejaswini, [“On History-Deterministic One-Counter Nets”](https://doi.org/10.1007/978-3-031-30829-1_11), FoSSaCS 2023, §2, pp. 221–222 (acceptance and Remark 1), and §4.1, Theorem 19 and the following size bound, p. 231.
- Sougata Bose, David Purser and Patrick Totzke, [“History-Deterministic Vector Addition Systems”](https://doi.org/10.4230/LIPIcs.CONCUR.2023.18), CONCUR 2023, LIPIcs 279, article 18, §5, proof of Theorem 11, p. 18:10, and §5.3, discussion of Theorem 19, p. 18:14.
