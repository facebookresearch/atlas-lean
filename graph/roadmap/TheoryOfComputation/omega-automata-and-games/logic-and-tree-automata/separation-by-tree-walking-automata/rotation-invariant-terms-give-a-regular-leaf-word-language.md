# Along iterates of a rotation-invariant term, a tree-walking language is a regular word language

If a binary term is rotation-invariant for a tree language recognized by a deterministic tree-walking automaton, then on trees built from that term with leaves at the ports, membership in the language depends only on the word of leaves, through a regular word language.

**Lemma (Bojańczyk).** Let $\Sigma$ be a finite ranked alphabet that has a letter $a$ of arity $2$ and a nullary letter $c$, let $\Gamma$ be the set of letters of arity $0$ in $\Sigma$, and let $L \subseteq \mathrm{trees}\,\Sigma$ be recognized by a [deterministic tree-walking automaton](deterministic-tree-walking-automata.md). Let $t \in \mathrm{trees}_2 \{a, c\}$ be a binary term such that $t(t(*, *), *)$ and $t(*, t(*, *))$ are [$L$-equivalent](terms-and-equivalence-relative-to-a-tree-language.md), and let $t^*$ denote the least set of terms containing the unary term $*$ and closed under passing from $t_1$ and $t_2$ to $t(t_1, t_2)$. Then there is a [regular language](../../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md) $K \subseteq \Gamma^*$ such that

$$
a_1 \cdots a_n \in K \iff s(a_1, \dots, a_n) \in L
$$

for every $n \ge 2$, all letters $a_1, \dots, a_n \in \Gamma$ and every $n$-ary term $s \in t^*$.

## Remarks

The source's claims beyond the statement above. For terms $s$ in $t^*$, membership of $s(a_1, \dots, a_n)$ in $L$ thus depends only on how many ports $s$ has, not on how $s$ branches (Section 3, p. 6). By the [rotation lemma](rotation-lemma-for-deterministic-tree-walking-automata.md), a term $t$ as in the hypothesis exists for every such $L$.

## Depends on

- [Deterministic tree-walking automata](deterministic-tree-walking-automata.md)
- [Terms over a ranked alphabet and equivalence relative to a tree language](terms-and-equivalence-relative-to-a-tree-language.md)
- [Regular languages](../../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)

## Proof depends on

- [Deterministic tree-walking automata recognize only regular tree languages](tree-walking-automata-recognize-regular-tree-languages.md)

## Sources

- Mikołaj Bojańczyk, *It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton*, Fundamenta Informaticae 154(1–4), 2017, pp. 37–46, doi:10.3233/FI-2017-1551; read in arXiv:1703.04997v2, whose numbering and pages are used here: the definition of $t^*$ and Lemma 3.4 (Section 3, p. 5), and its proof (p. 6).
