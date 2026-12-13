# Non-global Parikh tree automata and their languages

Let $m\ge 1$. A non-global Parikh tree automaton without reset (an $m$-PTA) consists of a finite state set $Q$, a finite ranked alphabet $\Sigma$, an initial state $q_0\in Q$, a finite transition set $\Delta$, and a semilinear constraint $C\subseteq\mathbb N^m$. Here $\mathbb N$ includes zero. Each symbol has a rank (number of ordered children); $T_\Sigma$ consists of the finite trees in which each symbol has that many children. The constraint is given as a finite union of linear sets, each specified by a base vector and a finite list of period vectors: a linear set contains the base plus all nonnegative integer combinations of the periods.

A computation starts with $(q_0,\mathbf 0)$ at the root. At any unresolved position labelled $(q,w)$ it may apply one of the following rules of $\Delta$:

- For a symbol $\sigma$ of rank $n\ge 1$, a rule $q\to\sigma(q_1(d_1),\ldots,q_n(d_n))$ produces a node labelled $\sigma$ with children $(q_i,w+d_i)$. Each $q_i$ is in $Q$ and each $d_i$ is in $\mathbb N^m$. Each child receives its own copy of $w$; the increments may differ between children.
- For a symbol $\alpha$ of rank zero, a rule $q\to\alpha$ replaces $(q,w)$ by the leaf $\alpha$ only if $w\in C$.

The language $L(\mathcal A)$ is the set of $t\in T_\Sigma$ obtainable by finitely many such rewrites, with no unresolved position remaining. Thus the constraint is tested at every leaf, not on a sum over the whole tree.

## Depends on

- [Ranked alphabets and their finite ground trees](../../../omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md)
- [Semilinear sets of vectors](../../../context-free-languages/closure-and-pumping/parikh-images-and-semilinear-sets/is-semilinear.md)

## Proof depends on

None.

## Sources

- L. Herrmann and J. Osterholzer, [“Non-Global Parikh Tree Automata”](https://doi.org/10.4204/EPTCS.407.8), *EPTCS* 407 (NCMA 2024), §2, pp. 102–103 (trees and semilinear sets); §4, p. 106 (rewrite semantics); §4.1, p. 107 (the reset-free restriction).
