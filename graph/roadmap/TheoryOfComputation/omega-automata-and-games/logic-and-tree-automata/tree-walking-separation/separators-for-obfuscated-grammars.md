# Word and tree separators for obfuscated grammars

Let $G,H$ be binary-form context-free grammars with the same finite terminal alphabet $\Gamma$. Form their Kopczyński obfuscations as in the binary grammar construction, using the same fresh binary letter $a$ and nullary letter $c$. Then the following are equivalent:

1. Some deterministic tree-walking automaton on the ranked alphabet $\Gamma\cup\{a,c\}$ recognizes a language containing $\operatorname{kop}(G)$ and disjoint from $\operatorname{kop}(H)$.
2. Some regular word language $R\subseteq\Gamma^*$ contains $L(G)$ and is disjoint from $L(H)$.

For the word-to-tree implication, Bojańczyk uses a depth-first traversal to test a regular condition on the sequence of leaves. For the converse, he chooses a rotation term for the separating automaton and substitutes that same term at every binary node of a derivation. Lemma 3.4 supplies the regular word test on iterates of the chosen term.

## Depends on

- [Kopczyński obfuscation of a context-free grammar](kopczynski-obfuscation.md)
- [Deterministic tree-walking automata](deterministic-tree-walking-automata.md)
- [Regular word languages](../../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)
- [Context-free grammars and their languages](../../../context-free-languages/grammars-and-pushdown-automata/context-free-languages.md)

## Proof depends on

- [Testing a regular language on the leaf sequence](regular-tests-on-the-leaf-sequence.md)
- [Rotation lemma for deterministic tree-walking automata](rotation-lemma-for-tree-walking-automata.md)
- [A regular word test on iterates of a rotation term](regular-word-test-on-rotation-terms.md)

## Sources

- M. Bojańczyk, [“It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton”](https://doi.org/10.3233/FI-2017-1551), *Fundamenta Informaticae* 154 (2017), 37–46; [arXiv:1703.04997v2](https://arxiv.org/pdf/1703.04997v2), §3, Lemma 3.3 and its proof using Lemmas 3.2 and 3.4.
