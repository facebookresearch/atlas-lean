# The reduction from words to universal trees preserves nonemptiness

Let $A=(Q,q_0,\delta)$ be a [simple probabilistic word automaton](simple-probabilistic-word-automata.md)
over a finite alphabet $\Sigma$, with $F\subseteq Q$ as the set to visit only finitely often.
Construct the tree automaton $U_A=(Q,q_0,\Delta)$ over $\Sigma$ as follows. For each $p\in Q$
and $a\in\Sigma$, write $\delta(p,a)=\tfrac12[r]+\tfrac12[s]$, where $[x]$ is unit mass at $x$.
Include precisely the transitions

$$
(p,a,r,s)\quad\text{and}\quad(p,a,s,r)
$$

at $p,a$, allowing $r=s$.

Then some infinite word is accepted almost surely by $A$ if and only if some infinite binary tree
is accepted by $U_A$ under universal qualitative semantics:

$$
L_{\mathrm{word}}(A,F)\ne\varnothing\quad\Longleftrightarrow\quad L_{\forall}(U_A,F)\ne\varnothing.
$$

## Depends on

- [Simple probabilistic word automata](simple-probabilistic-word-automata.md)
- [Almost-sure co-Büchi language on infinite words](almost-sure-co-buchi-word-language.md)
- [Labelled infinite binary trees](infinite-tree-automata-model/tree.md)
- [Tree automaton data](infinite-tree-automata-model/buchi-tree-automata/buchi-tree-automaton.md)
- [Runs on a tree](infinite-tree-automata-model/buchi-tree-automata/is-run.md)
- [Universal qualitative co-Büchi language](universal-qualitative-language.md)

## Proof depends on

- [Almost-sure qualitative co-Büchi language of a probabilistic tree automaton](probabilistic-tree-language.md)
- [Run measure of a probabilistic tree automaton](probabilistic-run-measure.md)
- [Two probabilistic tree automata from a simple word automaton](two-probabilistic-tree-automata.md)
- [Testing qualitative co-Büchi acceptance by the run measure](qualitative-run-measure-criterion.md)
- [Duplicating a successor tests the words on almost every branch](duplicated-successors-and-branch-words.md)
- [Duplicating and randomly ordering successors give the same qualitative language](equal-qualitative-tree-languages.md)

## Sources

- R. Berthon et al., [*Alternating Tree Automata with Qualitative Semantics*](https://arxiv.org/abs/2002.03664v2),
  *ACM Transactions on Computational Logic* 22(1), article 7, 2020. See arXiv:2002.03664v2, §§2.3–2.5,
  Lemmas 4.3–4.4 and the construction and nonemptiness equivalence in the proof of Theorem 4.2, p. 19.
