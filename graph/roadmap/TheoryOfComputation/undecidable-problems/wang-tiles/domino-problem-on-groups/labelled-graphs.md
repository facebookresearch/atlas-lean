# Labelled graphs

**Graphs.** A *graph* $\mathcal G$ is a set $V(\mathcal G)$ of vertices and a set $E(\mathcal G)$ of edges with a *tail* map $e \mapsto e^-$ and a *head* map $e \mapsto e^+$ from $E(\mathcal G)$ to $V(\mathcal G)$; loops and multiple edges are allowed. A *path* is a sequence of edges $(e_1, \dots, e_n)$ with $e_i^+ = e_{i+1}^-$ for $1 \le i < n$; it goes from $e_1^-$ to $e_n^+$. An *unoriented* graph also carries an involution $e \mapsto e'$ of $E(\mathcal G)$, the *reversal*, with $(e')^+ = e^-$. A *morphism* $\varphi : \mathcal G \to \mathcal H$ maps vertices to vertices and edges to edges, with $\varphi(e)^\pm = \varphi(e^\pm)$ (and $\varphi(e') = \varphi(e)'$ in the unoriented case).

**Labelled graphs.** Fix a graph $\mathcal A$. An *$\mathcal A$-labelled graph* is a graph $\mathcal G$ with a morphism $\alpha : \mathcal G \to \mathcal A$, its *labelling*: each vertex gets a label in $V(\mathcal A)$ and each edge a label in $E(\mathcal A)$ whose tail and head are the labels of the edge's tail and head. A morphism of $\mathcal A$-labelled graphs is a morphism of graphs that preserves the labels, and $\mathrm{Hom}_{\mathcal A}(\mathcal G, \mathcal H)$ denotes the set of these. A labelled graph is *weakly étale* if any two edges with the same label and the same tail, or with the same label and the same head, have the same tail and the same head.

For example, the *Cayley graph* of a group $G$ with finite generating set $S$ has vertex set $G$ and an edge $(g, s)$ from $g$ to $gs$ for all $g \in G$ and $s \in S$. It is labelled by the graph with one vertex and one loop $s$ for each $s \in S$, the edge $(g, s)$ having label $s$. When $S = S^{-1}$, the Cayley graph carries the reversal $(g, s)' = (gs, s^{-1})$, which makes it unoriented, and the labelling graph then carries the reversal $s' = s^{-1}$.

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)

## Sources

- L. Bartholdi and V. Salo, "Simulations and the lamplighter group", *Groups, Geometry, and Dynamics* 16(4):1461–1514, 2022, doi:[10.4171/GGD/692](https://doi.org/10.4171/GGD/692); read as arXiv:2010.14299v2, whose numbering is used here: Section 2.1, Definition 2.1 (graphs, morphisms, weakly étale graphs); Section 2.2 (labelled graphs, with the involution on the labels in the unoriented case) and Example 2.2 (Cayley graphs).
