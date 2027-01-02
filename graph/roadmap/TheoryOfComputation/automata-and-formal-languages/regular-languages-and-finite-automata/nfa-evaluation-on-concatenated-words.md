# NFA evaluation on concatenated words

Let $M$ be a nondeterministic automaton with alphabet $\Sigma$, state set $Q$, transition function $\delta:Q\times\Sigma\to\mathcal P(Q)$ and sets of initial and accepting states. The alphabet and state set need not be finite. For a set $S\subseteq Q$ and a finite word $w$, write $E(S,w)$ for the set obtained by starting at $S$ and, for each successive letter $a$, replacing the current set $U$ by $\bigcup_{p\in U}\delta(p,a)$. In particular, $E(S,\varepsilon)=S$ for the empty word $\varepsilon$.

For any two finite words $u,v$ over $\Sigma$ and any $S\subseteq Q$, including the empty set,

$$
E(S,uv)=E(E(S,u),v),
$$

where $uv$ denotes concatenation.

## Sources

- Mathlib, [`NFA.evalFrom_append`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/NFA.lean#L116-L120), with [the automaton and its set transition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/NFA.lean#L55-L73) and [word evaluation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/NFA.lean#L94-L103).
