# Terms over a ranked alphabet and equivalence relative to a tree language

Terms are trees with numbered holes into which other trees or terms are substituted, and two terms are equivalent relative to a tree language when no context and no filling of their holes can tell them apart by membership in the language.

Let $\Sigma$ be a finite ranked alphabet, with trees over $\Sigma$ as for [bottom-up finite tree automata](../bottom-up-finite-tree-automata.md), and let $*$ be a letter of arity $0$ not in $\Sigma$. For $n \ge 0$, an *$n$-ary term* over $\Sigma$ is a tree over $\Sigma \cup \{*\}$ in which $*$ labels exactly $n$ nodes, the *ports*, numbered from left to right. Write $\mathrm{trees}_n \Sigma$ for the set of $n$-ary terms over $\Sigma$, and $\mathrm{trees}\,\Sigma = \mathrm{trees}_0 \Sigma$ for the set of trees over $\Sigma$. For $t \in \mathrm{trees}_n \Sigma$ and terms $t_1, \dots, t_n$ over $\Sigma$, the term $t(t_1, \dots, t_n)$ is obtained from $t$ by replacing its $i$-th port by $t_i$ for every $i$; its arity is the sum of the arities of $t_1, \dots, t_n$. Every port is filled exactly once.

Given a tree language $L \subseteq \mathrm{trees}\,\Sigma$, two terms $t, t' \in \mathrm{trees}_n \Sigma$ are *$L$-equivalent* if

$$
s(t(s_1, \dots, s_n)) \in L \iff s(t'(s_1, \dots, s_n)) \in L
$$

for every unary term $s \in \mathrm{trees}_1 \Sigma$ and all trees $s_1, \dots, s_n \in \mathrm{trees}\,\Sigma$.

## Depends on

- [Bottom-up finite tree automata](../bottom-up-finite-tree-automata.md)

## Proof depends on

None.

## Sources

- Mikołaj Bojańczyk, *It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton*, Fundamenta Informaticae 154(1–4), 2017, pp. 37–46, doi:10.3233/FI-2017-1551; read in arXiv:1703.04997v2, whose numbering and pages are used here: Section 2, trees and terms (p. 2), and the definition of $L$-equivalence in Section 3 (p. 4).
