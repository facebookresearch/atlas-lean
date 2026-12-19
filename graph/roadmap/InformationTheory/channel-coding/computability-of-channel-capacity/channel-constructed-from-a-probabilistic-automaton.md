# The finite-state channel constructed from a probabilistic automaton

**Definition (Elkouss and Pérez-García, equations (6)–(7)).** Let $\mathcal A$ be a rational probabilistic finite automaton with state set $Q$, initial state $s_0$, accepting set $F\subseteq Q$, and alphabet $W$. For each $c\in W$, let $(X_c)_{s,s'}$ be the probability of moving from $s'$ to $s$ on reading $c$. Assume that $W$ contains a freeze letter that leaves each state unchanged and a reset letter that sends every state to $s_0$.

The finite-state channel $\mathbf V_{\mathcal A}$ has state set $Q$, initial state $s_0$, input alphabet $\{0,1\}\times W$, and output alphabet $\{0,1\}$. Given the previous state $s'$ and input $(b,c)$, the control letter $c$ selects the next-state law $q(s\mid (b,c),s')=(X_c)_{s,s'}$. The output bit $y$ is drawn independently of that next-state choice given $(b,c)$ and $s'$, with law

$$
p(y\mid (b,c),s')=\begin{cases} 1 & s'\in F\text{ and }y=b, \\ 0 & s'\in F\text{ and }y\ne b, \\ 1/2 & s'\notin F. \end{cases}
$$

Thus it is the state before the transition, not the state reached by reading $c$, that determines whether the data bit passes through unchanged.

## Depends on

- [Finite-state channels and their capacity](finite-state-channels.md)
- [Probabilistic automata and cut-point languages](../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md)

## Sources

- D. Elkouss and D. Pérez-García, “Memory effects can make the transmission capability of a communication channel uncomputable,” Nature Communications 9 (2018), article 1149, https://doi.org/10.1038/s41467-018-03428-0; arXiv:1601.06101v3, Methods, Definition 1 and equations (4)–(7), and Supplementary Note 1, equation (9).
