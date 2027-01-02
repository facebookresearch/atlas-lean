# Non-global Parikh tree automata

A non-global Parikh tree automaton builds a ranked tree from the root down, adds counter vectors along each path, and may produce a leaf only where the vector accumulated on the path lies in a fixed semilinear set.

Fix $m \ge 1$. An $m$-dimensional (non-global) *Parikh tree automaton* ($m$-PTA) $\mathcal A = (Q, \Sigma, q_0, \Delta, C)$ consists of finitely many states $Q$ with an initial state $q_0 \in Q$, a ranked alphabet $\Sigma$, with trees over $\Sigma$ as for [bottom-up finite tree automata](../../../omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md), a [semilinear set](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md) $C \subseteq \mathbb N^m$, and finitely many transitions in $\Delta$, each of the form $q \to \sigma(q_1(d_1), \ldots, q_n(d_n))$ with $\sigma \in \Sigma$ of rank $n$, $q, q_1, \ldots, q_n \in Q$ and $d_1, \ldots, d_n \in \mathbb N^m$.

A computation starts from the configuration $(q_0, \mathbf 0)$ at the root. A configuration $(q, w) \in Q \times \mathbb N^m$ at a node may be rewritten by a transition $q \to \sigma(q_1(d_1), \ldots, q_n(d_n))$ with $n \ge 1$ into the symbol $\sigma$ with children in the configurations $(q_1, w + d_1), \ldots, (q_n, w + d_n)$, and by a transition $q \to \alpha$ with $\alpha$ of rank $0$ into the leaf $\alpha$, but only if $w \in C$. The language $L(\mathcal A)$ is the set of trees over $\Sigma$ produced by a computation from $(q_0, \mathbf 0)$.

An automaton is *given by finite data* when $Q$, $q_0$, $\Sigma$ with its ranks and $\Delta$ are listed, with the vectors of the transitions in binary, and $C$ is presented as a finite union of linear sets $\{d_0 + \sum_{i=1}^{l} m_i d_i : m_i \in \mathbb N\}$, each given by its base $d_0$ and periods $d_1, \dots, d_l$.

## Depends on

- [Bottom-up finite tree automata](../../../omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md)
- [Semilinear set](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md)

## Proof depends on

None.

## Sources

- L. Herrmann and J. Osterholzer, "Non-Global Parikh Tree Automata", in *Proceedings of the 14th International Workshop on Non-Classical Models of Automata and Applications (NCMA 2024)*, Electronic Proceedings in Theoretical Computer Science 407, 2024, pp. 100–117, doi:[10.4204/EPTCS.407.8](https://doi.org/10.4204/EPTCS.407.8); read as arXiv:2409.06973v1, whose numbering and pages are used here: Section 2, ranked alphabets and trees (p. 102); Section 4, the definition and semantics of $m$-PTAR, the paper's more general automata with a reset operation that sets the counters of a child back to $\mathbf 0$ (p. 106); Section 4.1, $m$-PTA, the $m$-PTAR without resets, and linearity (p. 107).
