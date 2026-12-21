# Language of a deterministic automaton

Let $M$ be a deterministic automaton with alphabet $\Sigma$, state set $Q$, initial state
$q_0$, transition function $\delta$ and accepting set $F$. Neither $\Sigma$ nor $Q$ need be
finite. The language $L(M)$ consists of the finite words over $\Sigma$ for which the following
run ends in $F$: start at $q_0$ and, reading from left to right, replace the current state $q$
by $\delta(q,a)$ for each letter $a$ read. On the empty word the run ends at $q_0$.

## Sources

- Fox Thomson, Chris Wong and Rudy Peterson, Mathlib, [`DFA.accepts`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/DFA.lean#L69-L125).
