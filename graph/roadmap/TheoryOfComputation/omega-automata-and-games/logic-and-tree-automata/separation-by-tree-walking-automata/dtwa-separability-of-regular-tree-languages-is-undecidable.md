# Separability of regular tree languages by deterministic tree-walking automata is undecidable

No algorithm decides, given a finite ranked alphabet and two regular languages of finite trees over it, whether some deterministic tree-walking automaton accepts every tree of the first language and no tree of the second.

Trees are finite, sibling-ordered and labeled by a finite ranked alphabet $\Sigma$, each node having as many children as the arity of its label; regular tree languages are those recognized by [bottom-up finite tree automata](../bottom-up-finite-tree-automata.md). A set $M$ *separates* $L$ from $K$ if $L \subseteq M$ and $M \cap K = \emptyset$.

**Theorem (Bojańczyk).** It is undecidable, given a finite ranked alphabet $\Sigma$ and two bottom-up finite tree automata over $\Sigma$ recognizing tree languages $L$ and $K$, whether some [deterministic tree-walking automaton](deterministic-tree-walking-automata.md) over $\Sigma$ accepts every tree of $L$ and no tree of $K$.

## Remarks

The source's claims beyond the statement above. Most natural properties of a single regular language are decidable, and this is an undecidable property of a pair of regular tree languages (Section 1, p. 1). It is close to Kopczyński's theorem that [regular separability of binary flattened tree grammars is undecidable](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/visibly-pushdown-languages/regular-separability-of-binary-flattened-tree-gr.md), which concerns separation of visibly pushdown word languages by regular word languages (Section 1, pp. 1–2). The argument works for every class of regular tree languages for which the [rotation lemma](rotation-lemma-for-deterministic-tree-walking-automata.md) holds and which can test whether the word of leaves belongs to a given regular word language; for nondeterministic tree-walking automata, however, the rotation lemma does not hold (Section 4, p. 7).

## Depends on

- [Bottom-up finite tree automata](../bottom-up-finite-tree-automata.md)
- [Recognizable tree language](../bottom-up-runs-and-languages/is-recognizable.md)
- [Deterministic tree-walking automata](deterministic-tree-walking-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Regular separability of disjoint context-free languages is undecidable](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/visibly-pushdown-languages/regular-separability-of-disjoint-cfls.md)
- [Chomsky normal form theorem](../../../automata-and-formal-languages/context-free-grammars-and-parsing/chomsky-normal-form/exists-chomsky-normal-form.md)
- [The Kopczyński obfuscation of a grammar is a computable regular tree language](kopczynski-obfuscation-is-a-regular-tree-language.md)
- [Tree-walking separation of Kopczyński obfuscations is regular separation of the grammars](tree-walking-separation-of-obfuscations-is-regular-separation.md)

## Sources

- Mikołaj Bojańczyk, *It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton*, Fundamenta Informaticae 154(1–4), 2017, pp. 37–46, doi:10.3233/FI-2017-1551; read in arXiv:1703.04997v2, whose numbering and pages are used here: Theorem 1.1 (Section 1, p. 1) and its proof (Section 3, pp. 3–7), with Theorem 3.1 (p. 3); Section 4 (p. 7).
