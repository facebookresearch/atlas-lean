# Nondeterministic automata with ε-moves

For an alphabet $\Sigma$ and a state set $Q$, choose sets $I,F\subseteq Q$ of initial and
accepting states, respectively. For each $q\in Q$ and label $b\in\Sigma\sqcup\{\varepsilon\}$,
the transition function gives a set $\delta(q,b)\subseteq Q$ of possible next states.
A move labelled by a letter reads that letter. A move labelled by $\varepsilon$ reads no input.
The subsets may be empty, and neither $Q$ nor $\Sigma$ has to be finite. The finite-state
case is called an $\varepsilon$-NFA.

## Sources

- Fox Thomson, Yaël Dillies and Anthony DeRossi, Mathlib, [`εNFA`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/EpsilonNFA.lean#L15-L48).
