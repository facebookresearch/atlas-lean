# The Kopczyński obfuscation of a grammar is a computable regular tree language

The Kopczyński obfuscation of a context-free grammar in Chomsky normal form is regular as a tree language, and an automaton recognizing it is computable from the grammar.

**Lemma.** For every [context-free grammar](../../../automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md) $G$ that is in [Chomsky normal form](../../../automata-and-formal-languages/context-free-grammars-and-parsing/chomsky-normal-form/is-chomsky-normal-form.md) and has no rule whose right side is empty, the [Kopczyński obfuscation](kopczynski-obfuscation.md) $\mathrm{kop}(G)$ is [regular](../bottom-up-runs-and-languages/is-recognizable.md) as a tree language, and some [bottom-up finite tree automaton](../bottom-up-finite-tree-automata.md) recognizing it is computable from $G$.

## Depends on

- [Context-free languages](../../../automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)
- [Chomsky normal form](../../../automata-and-formal-languages/context-free-grammars-and-parsing/chomsky-normal-form/is-chomsky-normal-form.md)
- [Encoded context-free grammars](../../../decision-procedures/encodings-of-context-free-grammars/encoded-cfg.md)
- [Kopczyński obfuscation of a context-free grammar](kopczynski-obfuscation.md)
- [Recognizable tree language](../bottom-up-runs-and-languages/is-recognizable.md)
- [Bottom-up finite tree automata](../bottom-up-finite-tree-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

Dependencies not recorded.

## Expansion

This node is still to be broken down. Its proof is not in the source read here, which asserts the statement without proof (Section 3, p. 5).

## Sources

- Mikołaj Bojańczyk, *It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton*, Fundamenta Informaticae 154(1–4), 2017, pp. 37–46, doi:10.3233/FI-2017-1551; read in arXiv:1703.04997v2, whose numbering and pages are used here: Section 3, the paragraph after the definition of the Kopczyński obfuscation (p. 5).
