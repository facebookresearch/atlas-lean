# Almost-sure co-Büchi language on infinite words

Let $A=(Q,q_0,\delta)$ have the transition table of a [probabilistic word automaton](../../automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md)
over a finite alphabet $\Sigma$: $Q$ is finite, $q_0\in Q$ and $\delta(p,a)$ is a distribution on $Q$
for each state $p$ and letter $a$. Fix $F\subseteq Q$.

For a word $w=w_0w_1\ldots\in\Sigma^\omega$, use the Markov chain on $Q\times\mathbb N$ starting
at $(q_0,0)$. From $(p,i)$ the probability of going to $(q,i+1)$ is $\delta(p,w_i)(q)$.
Let $P_A^w$ be its path law, and write $X_i$ for the state in $Q$ at time $i$.

The **almost-sure co-Büchi language** is

$$
L_{\mathrm{word}}(A,F)=\{w\in\Sigma^\omega : P_A^w(\{i\ge 0:X_i\in F\}\text{ is finite})=1\}.
$$

## Depends on

- [Probabilistic automata and cut-point languages](../../automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md)
- [Markov chain path measure](../../../Probability/markov-chains/construction-of-markov-chains/markov-chain-path-measure.md)

## Proof depends on

None.

## Sources

- R. Berthon et al., [*Alternating Tree Automata with Qualitative Semantics*](https://arxiv.org/abs/2002.03664v2),
  *ACM Transactions on Computational Logic* 22(1), article 7, 2020. See arXiv:2002.03664v2,
  §2, p. 5 (path law), §§2.3–2.4, pp. 8–9 (automaton and infinite-word semantics).
