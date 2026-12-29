# Adjacency matrices of simple graphs

Let $G$ be a simple graph with vertex set $V$ and decidable adjacency, and let $R$ be a coefficient type with a designated zero and one. Its adjacency matrix is indexed by $V$ in both directions. The entry at $(u,v)$ is one if $u$ and $v$ are adjacent, and zero otherwise. No finiteness or ring operations are needed for the definition. A graph with no edges has the zero matrix, and if $V$ is empty there are no entries.

## Idea

Over the natural numbers on a finite graph, multiplication of adjacency matrices composes steps: a product entry sums over all intermediate vertices. This explains why powers can count walks, whereas the defining matrix itself records just one step.

## Statements

- [The vertex-by-vertex matrix of adjacency indicators](the-vertex-by-vertex-matrix-of-adjacency-indicat.md)
