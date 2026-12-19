# Unique Implication Points and the 1-UIP conflict cut

A Unique Implication Point (UIP) at the current conflict level $k \ge 1$ is a vertex at level $k$ dominating the conflict node $\kappa$ from the current decision literal $d_k$; the First UIP (1-UIP) is the UIP closest to $\kappa$, defining the canonical asserting conflict clause.

Let $G(M, F) = (V, E)$ be a conflict implication graph at decision level $k \ge 1$ with current decision literal $d_k \in V$ and conflict vertex $\kappa \in V$ such that at least one literal of $C_{\mathrm{conf}}$ has decision level $k$ (so $\kappa$ is reachable from $d_k$).

**Definition (Marques-Silva–Sakallah; Zhang–Madigan–Moskewicz–Malik; Beame–Kautz–Sabharwal).**

1. A *Unique Implication Point* (UIP) at decision level $k$ is a vertex $u \in V$ with $\mathrm{dl}(u) = k$ such that every directed path in $G(M, F)$ from $d_k$ to $\kappa$ passes through $u$.
2. A *conflict cut* $(A, B)$ is a bipartition of $V$ such that every decision vertex lies in the *reason side* $A$ and the conflict vertex satisfies $\kappa \in B$ (the *conflict side*). Its associated *conflict clause* is

$$
C(A, B) := \bigvee \{\bar{v} : v \in A \text{ has an outgoing edge } (v, w) \in E \text{ with } w \in B\}.
$$

3. A cut $(A, B)$ is a *UIP cut* for a UIP $u$ if $u \in A$ is the unique vertex of decision level $k$ on the boundary of $A$ (that is, $B$ consists of $\kappa$ together with all level-$k$ vertices reachable from $u$ strictly downstream of $u$ on paths to $\kappa$, while $A = V \setminus B$). The *First UIP* (1-UIP) is the UIP $u^*$ with no other UIP reachable from $u^*$ along paths to $\kappa$; its UIP cut yields the *1-UIP learned clause*, which contains $\overline{u^*}$ as its unique literal at decision level $k$.

## Depends on

- [CDCL implication graph](cdcl-implication-graph.md)
- [Conflict clauses and asserting clauses](../../../../propositional-logic/sat-solving/dpll-conflict-driven-clause-learning-and-solver-states/conflict-clauses-and-asserting-clauses.md)

## Proof depends on

- [CDCL implication graph](cdcl-implication-graph.md)

## Sources

- J. P. Marques-Silva and K. A. Sakallah, "GRASP: a search algorithm for propositional satisfiability", *IEEE Transactions on Computers* 48(5):506–521, 1999, [doi:10.1109/12.769433](https://doi.org/10.1109/12.769433) (Section 3.2: unique implication points).
- L. Zhang, C. F. Madigan, M. H. Moskewicz, and S. Malik, "Efficient conflict driven learning in a Boolean satisfiability solver", in *ICCAD 2001*, IEEE, 2001, pp. 279–285, [doi:10.1109/ICCAD.2001.968634](https://doi.org/10.1109/ICCAD.2001.968634) (Section 3: 1-UIP scheme and conflict cuts).
- P. Beame, H. Kautz, and A. Sabharwal, "Towards understanding and harnessing the potential of clause learning", *Journal of Artificial Intelligence Research* 22:319–351, 2004, [doi:10.1613/jair.1410](https://doi.org/10.1613/jair.1410) (Section 2.2: implication graphs, conflict cuts, and asserting schemes).
