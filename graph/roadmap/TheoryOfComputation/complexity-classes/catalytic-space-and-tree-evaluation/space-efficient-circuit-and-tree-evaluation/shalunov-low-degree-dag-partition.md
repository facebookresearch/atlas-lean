# Shalunov's low-degree DAG partition lemma

Let $G$ be a directed acyclic graph with $s$ vertices and maximum in-degree $d\gt 1$, and let $b\in[d,s]$ be an integer. Then there is a subdivision $G'$ of $G$ (obtained by replacing edges by directed paths through new vertices) and a partition $P$ of the vertices of $G'$ such that the quotient graph $G'/P$ is acyclic and:

1. every part of $P$ has at most $b$ vertices;
2. every vertex of the quotient graph $G'/P$ has in-degree at most $2$;
3. every directed path in $G'/P$ has fewer than $d\cdot s/b$ edges.

Here $G'/P$ has one vertex per part and, for distinct parts $A$ and $B$, an edge from $A$ to $B$ whenever some edge of $G'$ goes from $A$ to $B$; edges inside a part are discarded. Path lengths count edges. A refined version trades final in-degree against depth: there are also a subdivision and a partition with parts of at most $b$ vertices and acyclic quotient of in-degree at most $d+1$ in which every directed path of the quotient has at most $s/b$ edges.

## Proof sketch

First cut a topological ordering of $G$ into consecutive intervals of size at most $b/d$, producing a quotient DAG with about $d\cdot s/b$ parts, so its depth is bounded by its size regardless of the structure of $G$. The in-degree of a part can be as large as the number of wires entering it; subdividing those wires and routing them through binary merging trees placed inside parts of size at most $b$ reduces every in-degree to $2$ without lengthening any quotient path.

## Expansion

Proof prerequisites:

- [The Circuit Value Problem](../../../computational-complexity/reductions-and-completeness/completeness-other-classes/circuit-value-problem/cvp-dec.md)

## Sources

- Yakov Shalunov, "Improved Bounds on the Space Complexity of Circuit Evaluation", CCC (2026), arXiv:2504.20950.
