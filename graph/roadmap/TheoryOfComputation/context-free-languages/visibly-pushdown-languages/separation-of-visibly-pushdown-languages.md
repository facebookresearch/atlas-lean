# Regular separation of visibly pushdown languages is undecidable

Let two visibly pushdown automata be given over a common finite alphabet partitioned into calls, returns and internal letters. Suppose their accepted languages $L_1,L_2$ are disjoint. It is undecidable whether there exists a regular word language $R$ containing every word in $L_1$ and no word in $L_2$. The same undecidability holds for flattened finite tree automata: the input languages are the bracketed encodings of regular tree languages, and the separator is still a finite automaton on words.

## Proof idea

The instances supplied by the binary grammar reduction already encode regular sets of binary trees, and their bracketed word languages are visibly pushdown. Making the nesting visible to a pushdown automaton does not make the separation question decidable for word-automaton separators.

## Depends on

- [Visibly pushdown automata and visibly pushdown languages](visibly-pushdown-automata.md)
- [Bottom-up finite tree automata](../../omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md)
- [Regular separation of two word languages](separating-binary-flattened-tree-grammars/regular-separation.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Binary flattened tree grammars and their word encodings](binary-flattened-tree-grammars-and-regular-separ.md)
- [Regular separability of binary flattened tree grammars is undecidable](separating-binary-flattened-tree-grammars/bfg-separability.md)

## Sources

- E. Kopczyński, “Invisible Pushdown Languages”, *LICS 2016*, pp. 867–872, [doi:10.1145/2933575.2933579](https://doi.org/10.1145/2933575.2933579); [arXiv:1511.00289v1](https://arxiv.org/abs/1511.00289v1), §1 (the separation problem for visibly pushdown automata and flattened tree automata), §2 (the interpretation of binary flattened tree grammars), and Theorem 2.4.
