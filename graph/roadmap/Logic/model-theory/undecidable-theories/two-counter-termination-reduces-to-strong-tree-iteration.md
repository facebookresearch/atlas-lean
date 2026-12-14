# Termination of two-counter machines reduces to the first-order theory of the strong tree iteration

For every two-counter machine one can construct a first-order sentence with first-order quantification on siblings that holds in the strong tree iteration of the successor structure exactly when the machine terminates.

A *two-counter machine* $M$ is a numbered list of instructions on two counters $X_1, X_2$ over $\mathbb N$: increments, decrements (a decrement of $0$ gives $0$), zero tests and a stop instruction. Its computation starts in configuration $(1, 0, 0)$ (instruction $1$, both counters $0$), and $M$ *terminates* if the computation reaches the stop instruction.

**Lemma (Spelten, Thomas and Winter).** Let $\mathcal S = (\mathbb N, \mathrm{Suc})$ and let $\mathcal S^*_E$ be its [strong tree iteration with the equal-level relation](tree-iterations-with-the-equal-level-relation.md). For every two-counter machine $M$ one can construct a first-order sentence $\varphi_M$ with FO on siblings such that $M$ terminates from $(1, 0, 0)$ if and only if $\mathcal S^*_E \models \varphi_M$.

## Depends on

- [Tree iterations with the equal-level relation](tree-iterations-with-the-equal-level-relation.md)

## Proof depends on

None.

## Proof sketch

A computation $(\ell_0,m_0,n_0), \dots, (\ell_r,m_r,n_r)$ is coded by three finite paths of the same length, carrying the instruction numbers, the values of the first counter and the values of the second counter as their successive letters; each path is determined by its last node $x_0$, $x_1$, $x_2$, and $E(x_0,x_1) \wedge E(x_1,x_2)$ makes them equally long. A first-order sentence with FO on siblings states the initial condition at the children of the root, the update condition at every level (for instance, for "$3$ Inc$(X_2)$": the next instruction node is the number $4$, the next first-counter node is the clone of the current one, and the next second-counter node is the $\mathrm{Suc}$-successor of the clone of the current one), and that $x_0$ is the stop instruction.

## Sources

- Alex Spelten, Wolfgang Thomas and Sarah Winter, "Trees over infinite structures and path logics with synchronization", in *Proceedings 13th International Workshop on Verification of Infinite-State Systems (INFINITY 2011)*, Electronic Proceedings in Theoretical Computer Science 73, 2011, pp. 20–34, doi:10.4204/EPTCS.73.5; read as arXiv:1111.3107v1, <https://arxiv.org/abs/1111.3107v1>: Section 5, Theorem 13 and its proof.
