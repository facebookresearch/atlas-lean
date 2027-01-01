# Testing qualitative co-Büchi acceptance by the run measure

Fix a [probabilistic tree automaton](probabilistic-tree-language.md) $B=(Q,q_0,\eta)$ over a finite
alphabet $\Sigma$, a set $F\subseteq Q$ and a tree $t:\{0,1\}^*\to\Sigma$. Use the [run measure](probabilistic-run-measure.md)
$\nu_{B,t}$ on state labellings and the fair coin measure $\mu$ on branches. Let $G_F$ consist of those
labellings $\rho$ for which

$$
\mu\bigl(\{b\in\{0,1\}^\omega : \rho(b|_n)\in F\text{ for only finitely many }n\}\bigr)=1,
$$

where $b|_n$ is the length-$n$ prefix of $b$.

Then the test using the Markov chain and the test using whole runs agree:

$$
t\in L_{\mathrm{prob}}(B,F)\quad\Longleftrightarrow\quad \nu_{B,t}(G_F)=1.
$$

## Depends on

- [Labelled infinite binary trees](infinite-tree-automata-model/tree.md)
- [Fair coin product measure](../../../Probability/random-walks/recurrence-and-walks-on-graphs-and-groups/random-products-in-compact-groups/coin-measure.md)
- [Almost-sure qualitative co-Büchi language of a probabilistic tree automaton](probabilistic-tree-language.md)
- [Run measure of a probabilistic tree automaton](probabilistic-run-measure.md)

## Proof depends on

None.

## Sources

- R. Berthon et al., [*Alternating Tree Automata with Qualitative Semantics*](https://arxiv.org/abs/2002.03664v2),
  *ACM Transactions on Computational Logic* 22(1), article 7, 2020. See arXiv:2002.03664v2, §§2.5 and 2.7
  and the converse direction in the proof of Theorem 4.2, p. 19.
- A. Carayol, A. Haddad and O. Serre, [*Randomisation in Automata on Infinite Trees*](https://inria.hal.science/hal-01260669v1),
  *ACM Transactions on Computational Logic* 15(3), article 24, 2014. See HAL hal-01260669v1, §§4.1.2–4.1.3,
  Propositions 38 and 42, and §4.2, Proposition 45 (the chain there records the chosen pair before the branch step).
