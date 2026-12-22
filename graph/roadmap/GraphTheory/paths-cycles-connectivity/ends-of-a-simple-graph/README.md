# Ends of a simple graph

An end of a simple graph $G$ chooses, for each finite set $K$ of vertices, one connected component of the subgraph induced outside $K$. The choices must be compatible: if $K\subseteq L$, the component chosen outside $L$ lies in the component chosen outside $K$. Mathlib defines the set of ends to consist of all such choices. A finite graph, including the graph on no vertices, has no ends: taking $K$ to be its whole vertex set leaves no component to choose.

## Idea

Deleting finitely many vertices reveals directions in which the graph continues. Two such directions are different precisely when some finite deletion forces their compatible choices into different components.

## Statements

- [Compatible choices of components outside finite vertex sets](compatible-choices-of-components-outside-finite.md)
