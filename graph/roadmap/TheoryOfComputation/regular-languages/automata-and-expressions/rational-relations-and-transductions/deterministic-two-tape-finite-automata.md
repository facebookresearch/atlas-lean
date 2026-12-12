# Deterministic two-tape finite automata

A deterministic two-tape finite automaton checks a proposed input-output pair. Both tapes are read-only: the second word is supplied to the automaton, not produced by it.

Let $Q$, $\Sigma$ and $\Gamma$ be finite nonempty sets of states, input letters and output letters, respectively. The automaton has an initial state $q_0\in Q$, accepting states $F\subseteq Q$ and an end marker $\bot\notin\Sigma\cup\Gamma$. On a pair $(a,u)\in\Sigma^*\times\Gamma^*$, the tapes contain $a\bot$ and $u\bot$. Each head starts at the first symbol of its tape, which is the marker if the word is empty.

Until both heads are at their markers, the current state and **both** scanned symbols determine a unique next state and a move for each head: stay or advance one position. At least one head advances; a head scanning its marker stays. When both heads reach their markers the run stops without taking another transition. The recognized relation $L(A)$ consists of the pairs whose final state belongs to $F$. In particular, the empty pair is accepted exactly when $q_0\in F$.

## Depends on

- [Rational relations and transducers](rational-relations-and-transducers.md) (input-output relations on finite words)

## Sources

- E. Burjons, F. Frei and M. Raszyk, “From Finite-Valued Nondeterministic Transducers to Deterministic Two-Tape Automata,” [LICS 2021](https://doi.org/10.1109/LICS52264.2021.9470688). [arXiv:2005.13710v3](https://arxiv.org/abs/2005.13710v3), Section II, Definition 2 and the computation and acceptance convention immediately following it.
