# NFA reachability from a set of states

Let $M$ be a nondeterministic automaton over an alphabet $\Sigma$, with state set $Q$, sets of initial and accepting states and a transition function $\delta:Q\times\Sigma\to\mathcal P(Q)$. Neither $Q$ nor $\Sigma$ is required to be finite. For $S\subseteq Q$ and a finite word $w$, let $E(S,w)$ be the result of starting with $S$ and replacing the current set $U$ by $\bigcup_{p\in U}\delta(p,a)$ at each letter $a$ of $w$, from left to right.

For every $q\in Q$,

$$
q\in E(S,w)\quad\Longleftrightarrow\quad
\exists p\in S,\ q\in E(\{p\},w).
$$

This includes $S=\varnothing$ and the empty word $\varepsilon$, for which $E(S,\varepsilon)=S$.

## Sources

- Mathlib, [`NFA.mem_evalFrom_iff_exists`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/NFA.lean#L148-L151), with [the automaton and its set transition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/NFA.lean#L55-L73) and [word evaluation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/NFA.lean#L94-L103).
