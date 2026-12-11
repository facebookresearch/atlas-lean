# Word and tree separators for obfuscated grammars

Consider context-free grammars $G,H$ on the same finite terminal alphabet $\Gamma$, in the binary normal form $A\to BC$ or $A\to b$. Take the hard instances of the reduction, in which neither grammar generates a word of length less than two. Form both obfuscations with the same fresh binary letter $a$ and nullary letter $c$. Then the following are equivalent:

1. Some deterministic tree-walking automaton on the ranked alphabet $\Gamma\cup\{a,c\}$ recognizes a language containing $\operatorname{kop}(G)$ and disjoint from $\operatorname{kop}(H)$.
2. Some regular word language $R\subseteq\Gamma^*$ contains $L(G)$ and is disjoint from $L(H)$.

In the word-to-tree direction, the separator reads the original terminals in left-to-right leaf order; the extra nullary letter $c$ is structural, not an input letter of $R$. In the other direction, Bojańczyk chooses a rotation term for the separating automaton and replaces every binary node of a derivation by that same term. The regular word test on its iterates accepts the yields from $G$ and excludes the yields from $H$.

## Depends on

- [Kopczyński obfuscation of a context-free grammar](kopczynski-obfuscation.md)
- [Deterministic tree-walking automata](deterministic-tree-walking-automata.md)
- [Regular word languages](../../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)
- [Context-free grammars and their languages](../../../context-free-languages/grammars-and-pushdown-automata/context-free-languages.md)

## Proof depends on

- [Testing a regular language on the leaf sequence](regular-tests-on-the-leaf-sequence.md)
- [Regular languages are closed under inverse word morphisms](../../../regular-languages/syntactic-monoids/inverse-homomorphic-images-of-regular-languages/word-morphism-preimage-2.md)
- [Rotation lemma for deterministic tree-walking automata](rotation-lemma-for-tree-walking-automata.md)
- [A regular word test on iterates of a rotation term](regular-word-test-on-rotation-terms.md)

## Sources

- M. Bojańczyk, [“It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton”](https://doi.org/10.3233/FI-2017-1551), *Fundamenta Informaticae* 154 (2017), 37–46; [arXiv:1703.04997v2](https://arxiv.org/pdf/1703.04997v2), §3, Lemma 3.3 and its proof using Lemmas 3.2 and 3.4.
- E. Kopczyński, [“Invisible pushdown languages”](https://doi.org/10.1145/2933575.2933579), LICS 2016, 867–872; [arXiv:1511.00289v1](https://arxiv.org/pdf/1511.00289v1), §3, opening input restrictions and the projection erasing structural symbols in Lemma 3.1.
