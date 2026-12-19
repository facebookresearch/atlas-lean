# Strictness of the nondeterministic Mostowski index hierarchy on infinite trees

For each integer $n \ge 1$, consider the finite alphabet $\{0, 1, \dots, n\}$ and let $M_n$ be the set of [infinite binary trees](../../automata-on-infinite-trees/infinite-tree-automata-model/tree.md) $t : \{0, 1\}^* \to \{0, 1, \dots, n\}$ such that along every infinite branch $u \in \{0, 1\}^\omega$, $\limsup_{k \to \infty} t(u|_k)$ is even. Similarly, let $N_n$ be the set of infinite binary trees over $\{0, 1, \dots, n\}$ such that along every infinite branch $u \in \{0, 1\}^\omega$, $\limsup_{k \to \infty} t(u|_k)$ is odd.

**Theorem.** Under the max-parity convention for [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md), for every integer $n \ge 1$:

1. $M_n$ is $(0, n)$-feasible, but $(1, n + 1)$-unfeasible;
2. $N_n$ is $(1, n + 1)$-feasible, but $(0, n)$-unfeasible.

In particular, the nondeterministic Mostowski index hierarchy on infinite binary trees is strict and does not collapse at any finite level.

## Depends on

- [Tree](../../automata-on-infinite-trees/infinite-tree-automata-model/tree.md)
- [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Because $M_n$ and $N_n$ are recognized by deterministic parity tree automata of indices $(0, n)$ and $(1, n + 1)$ respectively, the same languages also witness that the deterministic Mostowski index hierarchy on infinite binary trees is strict (Niwiński and Walukiewicz, authors' preliminary copy, Section 2, p. 5 and footnote 6).

## Sources

- D. Niwiński and I. Walukiewicz, "Deciding Nondeterministic Hierarchy of Deterministic Tree Automata", *Electronic Notes in Theoretical Computer Science* 123 (2005), pp. 195–208, doi:10.1016/j.entcs.2004.05.015 (not read; unverified); read as the authors' preliminary copy (<https://www.labri.fr/perso/igw/Papers/igw-det-hier.pdf>), whose page numbers are used: Section 2, Theorem 2.1, p. 5 (stating parts 1 and 2 under the max-parity convention; the paper writes $\{l, r\}^\omega$ for $\{0, 1\}^\omega$ and $n \in \mathbb{N}$ while using $\omega$ for $\{0, 1, \dots\}$, stated here for $n \ge 1$; it credits the result to D. Niwiński, *On fixed-point clones*, ICALP 1986, LNCS 226, pp. 464–473, doi:10.1007/3-540-16761-7_96 (not read; unverified), and D. Niwiński, *Fixed points characterization of infinite behaviour of finite state systems*, Theoretical Computer Science 189 (1997), pp. 1–69 (not read; unverified)).
- C. Löding, *Logic and Automata over Infinite Trees*, Habilitation thesis, RWTH Aachen University, 2009: Section 5.1, p. 83 (strictness of the nondeterministic Mostowski index hierarchy under the max-parity convention).
