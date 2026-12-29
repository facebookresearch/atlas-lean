# Tree-walking separation of Kopczyński obfuscations is regular separation of the grammars

A deterministic tree-walking automaton separating the Kopczyński obfuscations of two grammars exists exactly when a regular word language separating the languages of the grammars exists.

A set $M$ *separates* a set $X$ from a set $Y$ if $X \subseteq M$ and $M \cap Y = \emptyset$; a [deterministic tree-walking automaton](deterministic-tree-walking-automata.md) separates two tree languages if the tree language it recognizes does.

**Lemma (Bojańczyk).** Let $G$ and $H$ be [context-free grammars](../../../automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md) in [Chomsky normal form](../../../automata-and-formal-languages/context-free-grammars-and-parsing/chomsky-normal-form/is-chomsky-normal-form.md) with no rule whose right side is empty and with the same terminals $\Gamma$, and let $\mathrm{kop}(G)$ and $\mathrm{kop}(H)$ be their [Kopczyński obfuscations](kopczynski-obfuscation.md), tree languages over $\Gamma \cup \{a, c\}$ built with the same fresh letters $a$ and $c$. The following are equivalent:

1. some deterministic tree-walking automaton separates $\mathrm{kop}(G)$ from $\mathrm{kop}(H)$;
2. some [regular language](../../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md) $K \subseteq \Gamma^*$ separates the [language](../../../automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md) of $G$ from the language of $H$.

## Depends on

- [Context-free languages](../../../automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)
- [Chomsky normal form](../../../automata-and-formal-languages/context-free-grammars-and-parsing/chomsky-normal-form/is-chomsky-normal-form.md)
- [Deterministic tree-walking automata](deterministic-tree-walking-automata.md)
- [Kopczyński obfuscation of a context-free grammar](kopczynski-obfuscation.md)
- [Regular languages](../../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)

## Proof depends on

- [Rotation lemma for deterministic tree-walking automata](rotation-lemma-for-deterministic-tree-walking-automata.md)
- [Along iterates of a rotation-invariant term, a tree-walking language is a regular word language](rotation-invariant-terms-give-a-regular-leaf-word-language.md)

## Sources

- Mikołaj Bojańczyk, *It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton*, Fundamenta Informaticae 154(1–4), 2017, pp. 37–46, doi:10.3233/FI-2017-1551; read in arXiv:1703.04997v2, whose numbering and pages are used here: the definition of separation (Section 3, p. 3), and Lemma 3.3 and its proof (Section 3, pp. 5–7).
