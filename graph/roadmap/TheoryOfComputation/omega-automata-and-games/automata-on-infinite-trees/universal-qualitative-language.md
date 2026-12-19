# Universal qualitative co-Büchi language

Let $\Sigma$ and $Q$ be finite. Use the [tree automaton data](infinite-tree-automata-model/buchi-tree-automata/buchi-tree-automaton.md)
$q_0\in Q$, $\Delta\subseteq Q\times\Sigma\times Q\times Q$ and $F\subseteq Q$, but use $F$ for a
**co-Büchi** test. Write $U=(Q,q_0,\Delta)$. On a tree $t:\{0,1\}^*\to\Sigma$, a run is a labelling
$\rho:\{0,1\}^*\to Q$ with $\rho(\varepsilon)=q_0$ at the root and
$(\rho(u),t(u),\rho(u0),\rho(u1))\in\Delta$ at every node $u$.

Let $\mu$ be the fair coin measure on infinite branches. The branches beginning with a finite word
$u$ have measure $2^{-|u|}$. For a branch $b$, write $b|_n$ for its prefix of length $n$.
The **universal qualitative co-Büchi language** $L_{\forall}(U,F)$ consists of the trees $t$ such that
for every run $\rho$ on $t$,

$$
\mu\bigl(\{b\in\{0,1\}^\omega : \{n\ge 0 : \rho(b|_n)\in F\}\text{ is finite}\}\bigr)=1.
$$

The measure-one test is made separately for each run. There is no requirement that a run exist.

## Depends on

- [Labelled infinite binary trees](infinite-tree-automata-model/tree.md)
- [Tree automaton data](infinite-tree-automata-model/buchi-tree-automata/buchi-tree-automaton.md)
- [Runs on a tree](infinite-tree-automata-model/buchi-tree-automata/is-run.md)
- [Fair coin product measure](../../../Probability/random-walks/recurrence-and-walks-on-graphs-and-groups/random-products-in-compact-groups/coin-measure.md)

## Proof depends on

None.

## Sources

- R. Berthon et al., [*Alternating Tree Automata with Qualitative Semantics*](https://arxiv.org/abs/2002.03664v2),
  *ACM Transactions on Computational Logic* 22(1), article 7, 2020. See arXiv:2002.03664v2, §2, p. 5
  (trees and branches), and §2.5, p. 10 (runs, branch measure and universal language).
