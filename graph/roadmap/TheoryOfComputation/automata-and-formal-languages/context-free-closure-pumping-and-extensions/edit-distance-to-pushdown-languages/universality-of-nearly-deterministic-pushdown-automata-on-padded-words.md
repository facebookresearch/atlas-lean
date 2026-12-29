# Universality of nearly-deterministic pushdown automata on padded words is undecidable

For an alphabet $\Gamma$ and a letter $\diamond \notin \Gamma$, let $R_\Gamma \subseteq (\Gamma \cup \{\diamond\})^*$ be the set of words $x_1 \diamond x_2 \diamond \cdots \diamond x_k$ with $k \ge 1$ and $x_1, \dots, x_k \in \Gamma$: the words of odd length that carry $\diamond$ at every even position and at no odd position. No algorithm decides, given $\Gamma$, $\diamond$ and a [nearly-deterministic pushdown automaton](nearly-deterministic-pushdown-automata.md) $A$ over $\Gamma \cup \{\diamond\}$ with $L(A) \subseteq R_\Gamma$, together with sets $\delta_1$ and $\delta_2$ as in the definition, whether $L(A) = R_\Gamma$. That is, no set of codes [decidable by a multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) contains the code of every such input $(\Gamma, \diamond, A, \delta_1, \delta_2)$ with $L(A) = R_\Gamma$ and the code of no such input with $L(A) \neq R_\Gamma$.

Codes are those of the page on [universality on nonempty words](universality-of-nearly-deterministic-pushdown-automata.md).

## Depends on

- [Nearly-deterministic pushdown automata](nearly-deterministic-pushdown-automata.md)
- [Edit distance from one language to another](edit-distance-between-languages.md), for the model of pushdown automata and their languages
- [Universality of nearly-deterministic pushdown automata on nonempty words is undecidable](universality-of-nearly-deterministic-pushdown-automata.md), for the coding of inputs
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of nearly-deterministic pushdown automata on nonempty words is undecidable](universality-of-nearly-deterministic-pushdown-automata.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The statement on padded words and its proof are derived here. A good expansion links a source that proves it, or states the steps of the proof given in the commit message that added this page as pages of their own and links them under Proof depends on.

## Sources

- Krishnendu Chatterjee, Thomas A. Henzinger, Rasmus Ibsen-Jensen and Jan Otop, "Edit Distance for Pushdown Automata", *Logical Methods in Computer Science* 13(3), 2017, paper 23, doi:[10.23638/LMCS-13(3:23)2017](https://doi.org/10.23638/LMCS-13(3:23)2017), read as arXiv:1504.08259v4 ([arXiv](https://arxiv.org/abs/1504.08259v4)), which is the typeset article, with its page numbers. It supplies the padding, $\diamond$ at every even position and at no odd position, as an assumption of the argument for Lemma 3.8 (p. 10), and the universality problem of Lemma 5.2 (p. 22); the restriction to words of odd length, the statement on padded words and its proof are derived here.
