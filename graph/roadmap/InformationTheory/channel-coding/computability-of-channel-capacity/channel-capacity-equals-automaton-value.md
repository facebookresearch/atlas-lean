# The capacity of the constructed channel equals the automaton value

**Theorem (Elkouss and Pérez-García, Theorem 1).** Let $\mathcal A$ be a rational probabilistic finite automaton with a designated initial state, a freeze letter, and a reset letter. Write $\operatorname{val}(\mathcal A)$ for the supremum, over all finite input words, of the probability that $\mathcal A$ ends in an accepting state when started in its initial state. Then the capacity in bits per channel use of the associated finite-state channel $\mathbf V_{\mathcal A}$ is

$$
C(\mathbf V_{\mathcal A})=\operatorname{val}(\mathcal A).
$$

For achievability, the authors repeat a control block consisting of a word whose acceptance probability is close to the supremum, a long run of freeze letters, and a reset. Freezing preserves the state reached by the word, while the reset makes the induced channel memoryless across blocks.

## Depends on

- [The finite-state channel constructed from a probabilistic automaton](channel-constructed-from-a-probabilistic-automaton.md)

## Sources

- D. Elkouss and D. Pérez-García, “Memory effects can make the transmission capability of a communication channel uncomputable,” Nature Communications 9 (2018), article 1149, https://doi.org/10.1038/s41467-018-03428-0; arXiv:1601.06101v3, Theorem 1, equation (8), Supplementary Note 1, equations (12)–(13), and the achievability discussion before “Formal statements of the main results.”
