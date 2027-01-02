# Duplicating a successor tests the words on almost every branch

Let $A=(Q,q_0,\delta)$ be a [simple probabilistic word automaton](simple-probabilistic-word-automata.md)
over a finite alphabet $\Sigma$, and fix $F\subseteq Q$. Let $A_1$ be the [probabilistic tree automaton](two-probabilistic-tree-automata.md)
that gives both children the successor drawn from the word transition.

For a tree $t:\{0,1\}^*\to\Sigma$ and a branch $b\in\{0,1\}^\omega$, write $t[b]$ for the word
whose letter at position $n\ge 0$ is $t(b|_n)$, the label of the length-$n$ prefix of $b$.
Use the fair coin measure $\mu$ on branches.

Then $A_1$ accepts $t$ almost surely with qualitative co-Büchi semantics exactly when almost every
branch spells a word accepted almost surely by $A$:

$$
t\in L_{\mathrm{prob}}(A_1,F)\quad\Longleftrightarrow\quad
\mu\bigl(\{b:t[b]\in L_{\mathrm{word}}(A,F)\}\bigr)=1.
$$

## Depends on

- [Labelled infinite binary trees](infinite-tree-automata-model/tree.md)
- [Fair coin product measure](../../../Probability/random-walks/recurrence-and-walks-on-graphs-and-groups/random-products-in-compact-groups/coin-measure.md)
- [Simple probabilistic word automata](simple-probabilistic-word-automata.md)
- [Almost-sure co-Büchi language on infinite words](almost-sure-co-buchi-word-language.md)
- [Almost-sure qualitative co-Büchi language of a probabilistic tree automaton](probabilistic-tree-language.md)
- [Two probabilistic tree automata from a simple word automaton](two-probabilistic-tree-automata.md)

## Proof depends on

- [Testing qualitative co-Büchi acceptance by the run measure](qualitative-run-measure-criterion.md)

## Sources

- R. Berthon et al., [*Alternating Tree Automata with Qualitative Semantics*](https://arxiv.org/abs/2002.03664v2),
  *ACM Transactions on Computational Logic* 22(1), article 7, 2020. See arXiv:2002.03664v2, §2, p. 5
  (branch words), §§2.4, 2.5 and 2.7, and Lemma 4.3 with the definition of $A_1$, pp. 18–19.
- A. Carayol, A. Haddad and O. Serre, [*Randomisation in Automata on Infinite Trees*](https://inria.hal.science/hal-01260669v1),
  *ACM Transactions on Computational Logic* 15(3), article 24, 2014. See HAL hal-01260669v1, §4.1.4,
  Proposition 43 and Claim 44, pp. 26–27 (the construction and the law along a branch).
