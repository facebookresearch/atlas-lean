# Undecidability of separation by a deterministic tree-walking automaton

The input is a pair of finite bottom-up tree automata over the same finite ranked alphabet $\Sigma$. Write $L_1,L_2$ for the languages of finite, ordered $\Sigma$-trees they recognize. No algorithm decides whether there is a deterministic tree-walking automaton that accepts every tree in $L_1$ and rejects every tree in $L_2$. A separating language must contain $L_1$ and be disjoint from $L_2$; there is no requirement on trees in neither language.

This is a property of a **pair** of regular languages, not a test of whether a given regular language is itself recognizable by a deterministic walker. Bojańczyk reduces regular separability of two context-free word languages to this problem. Kopczyński's grammar transformation computes regular tree languages from the two grammars. A regular separator of the words yields a walker testing the terminal leaves in order. Conversely, a rotation lemma for deterministic walkers extracts a regular word separator from a tree separator. Kopczyński used the same transformation for [regular separation of visibly pushdown languages](../../../context-free-languages/visibly-pushdown-languages/regular-separability-of-binary-flattened-tree-gr.md); Bojańczyk's proof handles the stronger separating device.

## Depends on

- [Bottom-up finite tree automata](../bottom-up-finite-tree-automata.md)
- [Deterministic tree-walking automata](deterministic-tree-walking-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting normal form for deterministic tree walkers](halting-normal-form-for-tree-walkers.md)
- [Regular separability of context-free word languages is undecidable](regular-separability-of-context-free-grammars.md)
- [A bottom-up automaton for a grammar obfuscation](effective-regularity-of-obfuscation.md)
- [Word and tree separators for obfuscated grammars](separators-for-obfuscated-grammars.md)

## Sources

- M. Bojańczyk, [“It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton”](https://doi.org/10.3233/FI-2017-1551), *Fundamenta Informaticae* 154(1–4) (2017), 37–46; [arXiv:1703.04997v2](https://arxiv.org/pdf/1703.04997v2), Theorem 1.1, the comparison in §1 and the reduction in §3 (Theorem 3.1 and Lemmas 3.2–3.4).
