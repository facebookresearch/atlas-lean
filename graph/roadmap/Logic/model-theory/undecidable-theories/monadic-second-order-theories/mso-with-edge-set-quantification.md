# Monadic second-order logic with edge-set quantification

**Definition.** Let $G=(V,E)$ be a finite simple undirected graph with nonempty vertex set $V$, given by its adjacency relation $E\subseteq V\times V$, which is symmetric and irreflexive. In $\mathrm{MSO}_2$ on $G$, first-order variables range over vertices, and second-order variables have two sorts: vertex-set variables range over subsets of $V$, and edge-set variables range over subsets of the relation $E$, that is, over sets of ordered adjacent pairs, which need not be symmetric.

The atomic formulas are:

- $x=y$, true when $x$ and $y$ denote the same vertex;
- $E(x,y)$, true when $(x,y)\in E$, that is, when $x$ and $y$ are adjacent;
- $X(x)$, true when $x$ belongs to the vertex set $X$;
- $F(x,y)$, true when the ordered pair $(x,y)$ belongs to $F$.

Thus edge-set variables are guarded by $E$: $F(x,y)$ can hold only if $E(x,y)$ holds. It does not imply $F(y,x)$: on a graph with one edge between $a$ and $b$, the set $F=\{(a,b)\}$ is allowed. Formulas are built from these atoms by Boolean connectives and by existential and universal quantification over vertices, vertex sets, and edge sets.

## Depends on

- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Monadic second-order logic with one binary relation](monadic-second-order-logic-one-binary-relation.md)

## Sources

- T. Kotek, H. Veith and F. Zuleger, "Monadic second order finite satisfiability and unbounded tree-width", *25th EACSL Annual Conference on Computer Science Logic (CSL 2016)*, LIPIcs 62, article 13, doi:10.4230/LIPIcs.CSL.2016.13; <https://arxiv.org/abs/1505.06622v2>, Section 1, paragraph introducing items (1)–(3), p. 1 (quantification over edge sets), and Section 8.1, Remark 1, p. 18 (guarded variables ranging over subsets of a relation).
