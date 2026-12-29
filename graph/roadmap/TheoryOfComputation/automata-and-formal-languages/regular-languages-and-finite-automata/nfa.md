# Nondeterministic automata on words

For an alphabet $\Sigma$ and a state set $Q$, a nondeterministic automaton has two subsets
of $Q$: the initial states $I$ and the accepting states $F$. Its transition function assigns
to each $q\in Q$ and $a\in\Sigma$ a set $\delta(q,a)\subseteq Q$ of possible next states.
These subsets may be empty. Neither $Q$ nor $\Sigma$ has to be finite. A nondeterministic
finite automaton (NFA) uses a finite $Q$.

## Sources

- Fox Thomson, Maja Kądziołka, Chris Wong and Rudy Peterson, Mathlib, [`NFA`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/NFA.lean#L25-L61).
