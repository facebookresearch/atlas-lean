# Recognizing accepting runs as words of transitions

Let $A=(Q,\Delta,I,F)$ be a finite automaton over a finite alphabet $\Sigma$, with transition relation $\Delta\subseteq Q\times\Sigma\times Q$, initial states $I$ and final states $F$. Form a new automaton $R_A$ with the same states, initial states and final states, but alphabet $\Delta$: each transition $(s,a,t)$ of $A$ becomes the transition from $s$ to $t$ labeled by the triple $(s,a,t)$. Write $\pi:\Delta^*\to\Sigma^*$ for the map reading the middle letter of each triple.

For every **nonempty** transition word $u$, $R_A$ accepts $u$ if and only if $u$ is an accepting run of $A$ on $\pi(u)$. Thus for each nonempty input word $w$, the number of words accepted by $R_A$ with projection $w$ is the number of accepting runs of $A$ on $w$.

## Depends on

- [Encoded nondeterministic finite automata](../../../decision-procedures/encoded-finite-automata/encoded-nfa.md) (here every transition consumes one letter)

## Proof depends on

None.

## Sources

- D. Kuske, J. Liu and M. Lohrey, [*The Isomorphism Problem on Classes of Automatic Structures*](https://arxiv.org/abs/1001.2086v1), §3, Lemma 3 and the following paragraph. The regular language of nonempty accepting runs and its label map are constructed in §2.3 of their [*The Isomorphism Problem on Classes of Automatic Structures with Transitive Relations*](https://doi.org/10.1090/S0002-9947-2013-05766-2), *Transactions of the American Mathematical Society* 365 (2013).
