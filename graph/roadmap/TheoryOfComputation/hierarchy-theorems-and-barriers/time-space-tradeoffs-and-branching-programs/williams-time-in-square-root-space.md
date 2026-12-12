# Williams: time t is simulable in space √(t log t)

Williams proved that every multitape Turing machine running in time t can be simulated in space about the square root of t log t, by reducing time-bounded computation to Tree Evaluation and using the Cook–Mertz algorithm.

**Theorem (Williams, 2025).** For every function $t : \mathbb{N} \to \mathbb{N}$ with $t(n) \ge n$, every language decided by a multitape Turing machine in time $t(n)$ is decided by a multitape Turing machine in space $O(\sqrt{t(n) \log t(n)})$. That is, $\mathrm{TIME}[t(n)] \subseteq \mathrm{SPACE}[\sqrt{t(n) \log t(n)}]$.

## Expansion

Make the machine block-respecting with block length $b$: time is divided into $B = \lceil t/b \rceil$ blocks of $b$ steps, and every tape into blocks of $b$ cells, so that during a time block each head stays within one tape block. The computation then corresponds to a computation graph on the time blocks, of constant in-degree, in which the content of a node (the relevant tape blocks and states at the end of the block) has $O(b)$ bits and is a function of the contents of its predecessors.

The graph is not known in advance: it is determined by the sequence of head movements between tape blocks, which is described by $O(B)$ labels of $O(1)$ bits each. The simulation enumerates these label sequences, using $O(t/b)$ space for the current guess. For a fixed guess, the final node is evaluated through an implicitly given instance of Tree Evaluation of height $h = O(t/b)$, constant fan-in $d$ and values of $O(b)$ bits, with one extra symbol FAIL. Each node's function simulates its $b$ steps from its children's values and returns FAIL if a child returned FAIL or if the simulated head movements disagree with the guessed labels. So a wrong guess yields FAIL at the root, and a correct guess yields the true final configuration. The function tables are never written down: each entry is recomputed on demand by an $O(b)$-space simulation.

The general Cook–Mertz bound, in the form stated by Williams (Theorem 2.2, from Cook–Mertz Theorem 7), evaluates such a tree in space $O(d\, b + h \log(d\, b))$ given this on-demand access. The older form $O(h \log k/\log h + h)$ for explicit tables does not suffice here. With $b = \sqrt{t \log t}$ the total space is $O(\sqrt{t \log t})$. If $t(n)$ is not space constructible within this bound, the simulation runs with $t' = n, 2n, 4n, \ldots$: for each $t'$ it searches for a guess whose root value is an accepting or rejecting halting configuration within $t'$ steps, and it increases $t'$ otherwise. It stops at the first $t' \ge t(n)$ at the latest, using space $O(\sqrt{t' \log t'}) = O(\sqrt{t(n) \log t(n)})$.

Key unstated prerequisites needed before this node is ready for formalization:

- Block-respecting simulation of multitape Turing machines (Hopcroft–Paul–Valiant) and the head-movement labels determining the computation graph.
- Tree Evaluation with $b$-bit values and fan-in $d$, and the Cook–Mertz bound $O(d b + h \log(d b))$ with on-demand function access (Cook–Mertz Theorem 7).
- The FAIL-propagation invariant certifying guessed graphs, and the doubling search over time bounds.

## Depends on

None.

## Proof depends on

- [Hopcroft–Paul–Valiant: multitape time t is simulable in space O(t / log t)](../../complexity-classes/catalytic-space-and-tree-evaluation/space-efficient-circuit-and-tree-evaluation/hopcroft-paul-valiant-time-in-space.md)

## Sources

- R. Williams, "Simulating time with square-root space", Proceedings of the 57th Annual ACM Symposium on Theory of Computing (STOC 2025), [doi:10.1145/3717823.3718225](https://doi.org/10.1145/3717823.3718225) (Theorem 1.1, with Theorem 2.2 for the general Tree Evaluation bound and the reduction from block-respecting computation).
- J. Cook and I. Mertz, "Tree evaluation is in space O(log n · log log n)", Proceedings of the 56th Annual ACM Symposium on Theory of Computing (STOC 2024), 1268–1278, [doi:10.1145/3618260.3649664](https://doi.org/10.1145/3618260.3649664) (Theorem 7, the general space bound for Tree Evaluation in terms of height, fan-in and value length).
