# Relabeling the inputs of a deterministic automaton

Let $M$ be a deterministic automaton over an alphabet $B$, with state set $Q$, transition function $\delta$, initial state $q_0$, and accepting set $F$. Given any letter map $f:A\to B$, form an automaton over $A$ with the same $Q$, $q_0$, and $F$, and with transition $(q,a)\mapsto\delta(q,f(a))$.

The language of the relabeled automaton is the preimage of the language of $M$ under letterwise application of $f$: for every word $w$ over $A$, including the empty word, the relabeled automaton accepts $w$ if and only if $M$ accepts the word obtained by applying $f$ to every letter of $w$.

## Sources

- Mathlib, [`DFA.comap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/DFA.lean#L192 "DFA.comap") and [`DFA.accepts_comap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/DFA.lean#L213 "DFA.accepts_comap").
