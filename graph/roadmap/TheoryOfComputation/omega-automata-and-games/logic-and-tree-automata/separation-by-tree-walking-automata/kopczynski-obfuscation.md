# Kopczyński obfuscation of a context-free grammar

The Kopczyński obfuscation of a grammar in Chomsky normal form is the set of trees obtained from its derivation trees by replacing each nonterminal node with an arbitrary binary term over two fresh letters.

Let $G$ be a [context-free grammar](../../../automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md) in [Chomsky normal form](../../../automata-and-formal-languages/context-free-grammars-and-parsing/chomsky-normal-form/is-chomsky-normal-form.md), with no rule whose right side is empty, whose terminal set is $\Gamma$ and whose nonterminal set is $N$. Rank the terminals with arity $0$ and the nonterminals with arity $2$; a derivation of $G$, from its initial nonterminal to a word of terminals, is then viewed as a tree over $\Gamma \cup N$ whose inner nodes carry the nonterminals rewritten by rules $A \to BC$ and whose leaves carry terminals. Let $a$ and $c$ be fresh letters of arities $2$ and $0$. For a derivation tree $t$, the set $\mathrm{kop}(t)$ of trees over $\Gamma \cup \{a, c\}$ is defined by recursion on $t$:

$$
\mathrm{kop}(\sigma) = \{\sigma\}, \qquad \mathrm{kop}(\sigma(t_1, t_2)) = \{ s(s_1, s_2) : s \in \mathrm{trees}_2 \{a, c\},\ s_1 \in \mathrm{kop}(t_1),\ s_2 \in \mathrm{kop}(t_2) \},
$$

the first case for a tree with a single node $\sigma$ and the second for a tree whose root $\sigma$ has the subtrees $t_1, t_2$, with [binary terms and substitution](terms-and-equivalence-relative-to-a-tree-language.md) over $\{a, c\}$. The *Kopczyński obfuscation* of $G$ is

$$
\mathrm{kop}(G) = \bigcup_{t \text{ a derivation of } G} \mathrm{kop}(t),
$$

so different occurrences of nonterminals may be replaced by different terms.

## Remarks

The source's claims beyond the statement above. Bojańczyk names the construction after Kopczyński, whose reduction showing that [regular separability of binary flattened tree grammars is undecidable](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/visibly-pushdown-languages/regular-separability-of-binary-flattened-tree-gr.md) uses the same transformation (Section 3, p. 5).

## Depends on

- [Context-free languages](../../../automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)
- [Chomsky normal form](../../../automata-and-formal-languages/context-free-grammars-and-parsing/chomsky-normal-form/is-chomsky-normal-form.md)
- [Terms over a ranked alphabet and equivalence relative to a tree language](terms-and-equivalence-relative-to-a-tree-language.md)

## Proof depends on

None.

## Sources

- Mikołaj Bojańczyk, *It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton*, Fundamenta Informaticae 154(1–4), 2017, pp. 37–46, doi:10.3233/FI-2017-1551; read in arXiv:1703.04997v2, whose numbering and pages are used here: Section 3, the Kopczyński obfuscation (pp. 4–5).
