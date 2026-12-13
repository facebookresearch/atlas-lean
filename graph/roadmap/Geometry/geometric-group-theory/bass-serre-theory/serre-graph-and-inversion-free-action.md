# Serre graphs and inversion-free group actions on trees

A Serre graph consists of vertices, oriented edges with origin and terminus maps, and a fixed-point-free edge-reversal involution; a group action on a Serre graph is inversion-free if no group element swaps an oriented edge with its reverse, and every action becomes inversion-free after barycentric subdivision.

**Definition (Serre graph and inversion-free action — Serre, Ch. I, §§2.1–3.1).**

1. A **Serre graph** $Y = (V, E, o, t, e \mapsto \bar{e})$ consists of a vertex set $V = V(Y)$, an oriented edge set $E = E(Y)$, origin and terminus maps $o, t : E \to V$, and an involution $e \mapsto \bar{e}$ on $E$ such that $\bar{e} \ne e$, $\overline{\bar{e}} = e$, and $o(\bar{e}) = t(e)$ for all $e \in E$. (Loops $o(e) = t(e)$ and multiple edges between two vertices are permitted.) An **orientation** of $Y$ is a subset $E^+ \subseteq E$ meeting each pair $\{e, \bar{e}\}$ in exactly one element.
2. A **path** of length $n \ge 0$ in $Y$ is a sequence of oriented edges $(e_1, \dots, e_n)$ with $t(e_i) = o(e_{i+1})$; it is **without backtracking** (reduced) if $e_{i+1} \ne \bar{e}_i$ for all $1 \le i < n$. A Serre graph is a **tree** if it is nonempty, connected, and has no nonempty reduced closed paths ($n \ge 1$ with $o(e_1) = t(e_n)$).
3. An action of a group $G$ by Serre-graph automorphisms on $X$ is **without inversions** if $g \cdot e \ne \bar{e}$ for all $g \in G$ and $e \in E(X)$. Whenever $G$ acts without inversions on $X$, the quotient $G \backslash X$ is canonically a Serre graph (with vertices $G \backslash V(X)$ and oriented edges $G \backslash E(X)$). Any action on a tree $T$ becomes inversion-free on the **barycentric subdivision** $T'$ obtained by inserting a midpoint vertex on every geometric edge $\{e, \bar{e}\}$.

## Depends on

- [Group action](../../../GroupTheory/permutation-groups/group-actions/group-action.md)

## Proof depends on

None.

## Sources

- Jean-Pierre Serre, *Trees*, Springer Monographs in Mathematics, Springer, 2003, [DOI 10.1007/978-3-642-61856-7](https://doi.org/10.1007/978-3-642-61856-7), Chapter I, Sections 2.1, 2.2, and 3.1.
