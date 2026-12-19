# Existence and uniqueness of the First UIP

In every CDCL conflict implication graph at decision level $k \ge 1$ where the current decision literal $d_k$ reaches $\kappa$, the set of UIPs at level $k$ is nonempty and totally ordered by DAG reachability, so a unique First UIP exists.

Let $G(M, F) = (V, E)$ be a conflict implication graph at decision level $k \ge 1$ in which every vertex at level $k$ is reachable from the unique decision literal $d_k$ at level $k$, and $\kappa$ has at least one incoming edge from a vertex at level $k$.

**Lemma.** Let $U_k \subseteq V$ be the set of Unique Implication Points at decision level $k$.

1. $d_k \in U_k$, so $U_k$ is nonempty and finite.
2. For any two distinct UIPs $u, v \in U_k$, either every path from $d_k$ to $\kappa$ visits $u$ strictly before $v$, or every such path visits $v$ strictly before $u$; in particular, reachability in $G(M, F)$ totally orders $U_k$ (matching the trail assignment order).
3. Consequently, $U_k$ has a unique maximum element $u^*$ in trail order (equivalently, the unique element of $U_k$ closest to $\kappa$), namely the First UIP.

**Proof.** Every path from $d_k$ to $\kappa$ starts at $d_k$, so $d_k \in U_k$. Let $u, v \in U_k$ be distinct and fix a directed path $\pi$ from $d_k$ to $\kappa$; both $u$ and $v$ lie on $\pi$, say with $u$ preceding $v$, giving a directed path $u \leadsto v$. If another directed path $\pi'$ from $d_k$ to $\kappa$ visited $v$ before $u$, it would provide a directed path $v \leadsto u$, which together with $u \leadsto v$ would form a directed cycle in the DAG $G(M, F)$, a contradiction. Thus $u$ strictly precedes $v$ on every path from $d_k$ to $\kappa$, so reachability totally orders the finite nonempty set $U_k$ and uniquely determines its last element $u^*$.

## Depends on

- [Unique Implication Points and the 1-UIP conflict cut](unique-implication-point-and-first-uip.md)

## Proof depends on

- [CDCL implication graph](cdcl-implication-graph.md)
- [Unique Implication Points and the 1-UIP conflict cut](unique-implication-point-and-first-uip.md)

## Sources

- L. Zhang, C. F. Madigan, M. H. Moskewicz, and S. Malik, "Efficient conflict driven learning in a Boolean satisfiability solver", in *ICCAD 2001*, IEEE, 2001, pp. 279–285, [doi:10.1109/ICCAD.2001.968634](https://doi.org/10.1109/ICCAD.2001.968634) (Section 3: total order of dominators / UIPs and uniqueness of 1-UIP).
- P. Beame, H. Kautz, and A. Sabharwal, "Towards understanding and harnessing the potential of clause learning", *Journal of Artificial Intelligence Research* 22:319–351, 2004, [doi:10.1613/jair.1410](https://doi.org/10.1613/jair.1410) (Section 2.2: existence and uniqueness of the first UIP).
