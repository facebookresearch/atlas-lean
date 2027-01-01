# Edit distance at most one to a deterministic pushdown automaton decides universality on padded words

Let the padded words $R_\Gamma$ be as on the page on [universality on padded words](universality-of-nearly-deterministic-pushdown-automata-on-padded-words.md), and code alphabets, automata and sets of transitions by natural numbers as on the page on [universality on nonempty words](universality-of-nearly-deterministic-pushdown-automata.md); *computable* refers to these codes. There is one computable map that sends each input $(\Gamma, \diamond, A, \delta_1, \delta_2)$ of the padded problem, that is, an alphabet $\Gamma$, a letter $\diamond \notin \Gamma$ and a [nearly-deterministic pushdown automaton](nearly-deterministic-pushdown-automata.md) $A$ over $\Gamma \cup \{\diamond\}$ with $L(A) \subseteq R_\Gamma$, given together with sets $\delta_1$ and $\delta_2$ as in the definition, to a deterministic pushdown automaton $A'$ over a finite alphabet $\Sigma' \supseteq \Gamma \cup \{\diamond\}$, in the model of the page on [edit distance between languages](edit-distance-between-languages.md), such that

$$
L(A) = R_\Gamma \quad\text{if and only if}\quad \mathrm{ed}(R_\Gamma, L(A')) \le 1,
$$

where the edit distance from $R_\Gamma$ to $L(A')$ is taken over $\Sigma'$.

## Depends on

- [Edit distance from one language to another](edit-distance-between-languages.md), for deterministic pushdown automata and the edit distance between languages
- [Nearly-deterministic pushdown automata](nearly-deterministic-pushdown-automata.md)
- [Universality of nearly-deterministic pushdown automata on padded words is undecidable](universality-of-nearly-deterministic-pushdown-automata-on-padded-words.md), for the padded words $R_\Gamma$
- [Universality of nearly-deterministic pushdown automata on nonempty words is undecidable](universality-of-nearly-deterministic-pushdown-automata.md), for the coding of inputs

## Proof depends on

None.

## Expansion

The modification of the source's construction and the proof are derived here. A good expansion links a source that gives this reduction, or states the steps of the proof given in the commit message that added this page as pages of their own and links them under Proof depends on.

## Sources

- Krishnendu Chatterjee, Thomas A. Henzinger, Rasmus Ibsen-Jensen and Jan Otop, "Edit Distance for Pushdown Automata", *Logical Methods in Computer Science* 13(3), 2017, paper 23, doi:[10.23638/LMCS-13(3:23)2017](https://doi.org/10.23638/LMCS-13(3:23)2017), read as arXiv:1504.08259v4 ([arXiv](https://arxiv.org/abs/1504.08259v4)), which is the typeset article, with its page numbers. It supplies the base construction, from the argument for Lemma 3.8 (pp. 10–11), which the argument for Proposition 4 (p. 22) reuses: a deterministic automaton with one index letter for each transition of $\delta_2$, read in place of the letter that this transition reads. The modification, in which the index letter is read in addition to that letter, and the proof are derived here.
