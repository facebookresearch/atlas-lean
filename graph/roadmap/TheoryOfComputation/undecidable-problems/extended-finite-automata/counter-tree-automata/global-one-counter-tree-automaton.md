# Global one-counter tree automata

A *global one-counter tree automaton* (GOCTA) $\mathcal A = (Q, \Sigma, q_0, \Delta)$ consists of a finite state set $Q$, a ranked alphabet $\Sigma$, an initial state $q_0 \in Q$ and a finite transition set $\Delta$. Trees over $\Sigma$ are the ground terms, as for [top-down tree automata](../../../omega-automata-and-games/logic-and-tree-automata/top-down-tree-automata.md). Each transition has one of two forms:

- an $\varepsilon$-transition $q \xrightarrow{p/z} q'$;
- a read-transition $q \xrightarrow{p/z} \sigma(q_1, \ldots, q_n)$ with $\sigma \in \Sigma$ of rank $n$.

Here $q, q', q_1, \ldots, q_n \in Q$, the test $p$ is one of $0$, $>0$ and $\top$, and the update $z$ is an integer.

A configuration is a pair $(\zeta, m)$ of a tree $\zeta$ over $\Sigma$ whose leaves may also carry states, and a counter value $m \in \mathbb N$. A transition from state $q$ applies to $(\zeta, m)$ when the first position of $\zeta$ in lexicographic order that carries a state carries $q$, the counter passes the test, and $m + z \ge 0$. The test $0$ requires $m = 0$, the test $>0$ requires $m \ge 1$, and $\top$ always passes. Applying the transition replaces that state by $q'$, or by $\sigma(q_1, \ldots, q_n)$, and the counter by $m + z$. So the single counter is carried along the whole traversal of the tree, across all branches.

A computation is successful on a tree $\xi$ over $\Sigma$, with no states, if it starts at $(q_0, 0)$ and ends at $(\xi, m)$ for some $m$. The language $L(\mathcal A)$ is the set of trees with a successful computation. When every transition has test $\top$ and update $0$, the counter plays no role, and the source calls the automaton a finite-state tree automaton.

## Depends on

- [Top-down tree automata](../../../omega-automata-and-games/logic-and-tree-automata/top-down-tree-automata.md)

## Sources

- Luisa Herrmann and Richard Mörbitz, "Global one-counter tree automata", *Theoretical Computer Science* 1071, 2026, article 115840, doi:[10.1016/j.tcs.2026.115840](https://doi.org/10.1016/j.tcs.2026.115840) (not read; unverified); read in [arXiv:2406.15090v1](https://arxiv.org/abs/2406.15090v1) (CC BY 4.0), whose numbering is used: Section 3, pp. 3–4, the automaton model, its computations and the special case of finite-state tree automata.
