# Eliminating useless symbols from a grammar with nonempty language

Let $G$ be a context-free grammar with start symbol $S$ and $L(G)\ne\varnothing$. First remove the symbols that cannot derive a terminal word, together with all productions mentioning them. In the remaining grammar remove the symbols not reachable from $S$, again removing the productions mentioning them. Both sets of symbols can be computed. The resulting grammar generates exactly $L(G)$ and has no useless symbols: every remaining symbol occurs in a derivation from $S$ to a terminal word.

## Depends on

- [Context-free languages](../grammars-and-pushdown-automata/context-free-languages.md)

## Proof depends on

- [Generating nonterminals](../../decision-procedures/emptiness-of-context-free-grammars/generating.md)
- [BFS lists exactly the reachable vertices](../../../ComputerScience/graph-algorithms/traversal-and-connectivity/breadth-first-search/order-mem-iff-reachable.md)

## Sources

- J. E. Hopcroft, R. Motwani and J. D. Ullman, [*Introduction to Automata Theory, Languages, and Computation*](https://www.informit.com/store/introduction-to-automata-theory-languages-and-computation-9780321462251), 3rd ed., §7.1, Theorems 7.2, 7.4 and 7.6.
- A. Bove, [*Finite Automata Theory and Formal Languages*, Lecture 13](https://www.cse.chalmers.se/edu/course.2018/TMV027/lec13.pdf), 7 May 2018, slides 3–9 (the two algorithms and the nonempty-language hypothesis).
