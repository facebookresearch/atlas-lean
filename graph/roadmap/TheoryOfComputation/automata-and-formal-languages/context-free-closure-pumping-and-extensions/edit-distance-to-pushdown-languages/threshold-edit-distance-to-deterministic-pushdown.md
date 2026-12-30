# Threshold edit distance to deterministic pushdown automata is undecidable

For each class $\mathcal C$ among DFA, NFA, DPDA and PDA, the [threshold edit distance problem](edit-distance-between-languages.md) $\mathrm{TED}(\mathcal C, \mathrm{DPDA})$ is undecidable. Already with DFA as the first class, no algorithm decides, given a DFA $A_1$, a DPDA $A_2$ and an integer $k \ge 0$, whether $\mathrm{ed}(L(A_1), L(A_2)) \le k$. The automata, their runs and their acceptance are those of the page on edit distance between languages.

The page assumes that letters, stack symbols and states are drawn from fixed countably infinite sets, that automata and inputs $(A_1, A_2, k)$ are coded by natural numbers through a Gödel numbering that is computable in both directions, and that a problem is *undecidable* when its set of codes of positive instances is not [decidable by a multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's claims beyond the statement above. For every class $\mathcal C$ among DFA, NFA, DPDA and PDA, the problems $\mathrm{TED}(\mathcal C, \mathrm{PDA})$ and $\mathrm{FED}(\mathcal C, \mathrm{PDA})$ are undecidable, and $\mathrm{FED}(\mathcal C, \mathrm{DPDA})$ is undecidable when $\mathcal C$ is DPDA or PDA (Proposition 3, p. 21). For $\mathcal C_1$ among DPDA and PDA and $\mathcal C_2$ among DFA and NFA, $\mathrm{TED}(\mathcal C_1, \mathcal C_2)$ is EXPTIME-complete (Theorem 3.1, p. 7). The source leaves the decidability of $\mathrm{FED}(\mathrm{DFA}, \mathrm{DPDA})$ open and conjectures that the problem is coNP-complete (Conjecture 5.3, p. 22).

## Depends on

- [Edit distance from one language to another](edit-distance-between-languages.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of nearly-deterministic pushdown automata on padded words is undecidable](universality-of-nearly-deterministic-pushdown-automata-on-padded-words.md)
- [Edit distance at most one to a deterministic pushdown automaton decides universality on padded words](edit-distance-one-to-a-dpda-decides-padded-universality.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Krishnendu Chatterjee, Thomas A. Henzinger, Rasmus Ibsen-Jensen and Jan Otop, "Edit Distance for Pushdown Automata", *Logical Methods in Computer Science* 13(3), 2017, paper 23, doi:[10.23638/LMCS-13(3:23)2017](https://doi.org/10.23638/LMCS-13(3:23)2017), read as arXiv:1504.08259v4 ([arXiv](https://arxiv.org/abs/1504.08259v4)), which is the typeset article, with its page numbers. It supplies the statement (Proposition 4, Section 5, p. 22) and the definitions (Sections 2.1 and 2.2, pp. 4–6); the proof here goes through the pages under Proof depends on instead of the source's argument.
