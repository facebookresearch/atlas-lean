# Deterministic automata on words

Fix an alphabet $\Sigma$ and a set $Q$ of states. A deterministic automaton on these sets
has an initial state $q_0\in Q$, a set $F\subseteq Q$ of accepting states and a transition
function $\delta:Q\times\Sigma\to Q$. Thus a state and a letter specify one next state.
Neither set has to be finite. A deterministic finite automaton (DFA) uses a finite $Q$.

## Sources

- Fox Thomson, Chris Wong and Rudy Peterson, Mathlib, [`DFA`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/DFA.lean#L57-L65).
