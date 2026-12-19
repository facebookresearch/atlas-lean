# Monadic second-order logic with edge-set quantification

**Definition.** Let $G=(V,E)$ be a finite simple undirected graph, with vertex set $V$ and edge set $E$. In $\mathrm{MSO}_2$ on $G$, first-order variables range over vertices, and second-order variables have two sorts: vertex-set variables range over subsets of $V$, and edge-set variables range over subsets of $E$.

The atomic formulas are:

- $x=y$, true when $x$ and $y$ denote the same vertex;
- $E(x,y)$, true when $\{x,y\}$ is an edge of $G$;
- $X(x)$, true when $x$ belongs to the vertex set $X$;
- $F(x,y)$, true when the unordered edge $\{x,y\}$ belongs to the edge set $F$.

Thus $F(x,y)$ can hold only if $E(x,y)$ holds, and $F(x,y)$ holds exactly when $F(y,x)$ holds. Formulas are built from these atoms by Boolean connectives and by existential and universal quantification over vertices, vertex sets, and edge sets.

## Depends on

- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Monadic second-order logic with one binary relation](monadic-second-order-logic-one-binary-relation.md)

## Sources

- T. Kotek, H. Veith and F. Zuleger, "Monadic second order finite satisfiability and unbounded tree-width", *25th EACSL Annual Conference on Computer Science Logic (CSL 2016)*, LIPIcs 62, article 13, doi:10.4230/LIPIcs.CSL.2016.13; <https://arxiv.org/abs/1505.06622v2>, Section 1, paragraph introducing items (1)–(3), p. 1 (quantification over edge sets), and Section 8.1, Remark 1, p. 18 (guarded variables ranging over subsets of a relation).
