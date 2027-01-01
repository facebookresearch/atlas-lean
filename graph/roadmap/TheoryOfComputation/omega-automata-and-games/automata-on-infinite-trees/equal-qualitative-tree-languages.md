# Duplicating and randomly ordering successors give the same qualitative language

Let $A=(Q,q_0,\delta)$ be a [simple probabilistic word automaton](simple-probabilistic-word-automata.md)
over a finite alphabet $\Sigma$, and fix $F\subseteq Q$. Of the [two associated tree automata](two-probabilistic-tree-automata.md),
$A_1$ duplicates a sampled successor, while $A_2$ puts the two successors in a uniformly random order.

These automata have the same almost-sure qualitative co-Büchi language:

$$
L_{\mathrm{prob}}(A_2,F)=L_{\mathrm{prob}}(A_1,F).
$$

## Depends on

- [Labelled infinite binary trees](infinite-tree-automata-model/tree.md)
- [Simple probabilistic word automata](simple-probabilistic-word-automata.md)
- [Almost-sure qualitative co-Büchi language of a probabilistic tree automaton](probabilistic-tree-language.md)
- [Two probabilistic tree automata from a simple word automaton](two-probabilistic-tree-automata.md)

## Proof depends on

- [Markov chain path measure](../../../Probability/markov-chains/construction-of-markov-chains/markov-chain-path-measure.md)

## Sources

- R. Berthon et al., [*Alternating Tree Automata with Qualitative Semantics*](https://arxiv.org/abs/2002.03664v2),
  *ACM Transactions on Computational Logic* 22(1), article 7, 2020. See arXiv:2002.03664v2, §§2.3 and 2.7,
  the constructions on p. 18 and Lemma 4.4 with the comparison of Markov chains immediately before it, p. 19.
