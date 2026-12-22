# Planar bipartite graphs are 3-choosable

Every bipartite simple graph on a finite vertex
type that is planar (`SimpleGraph.IsPlanar`: it has an injective straight-line drawing in the
plane in which two different edges meet only in common endpoints) is $3$-list-colourable
(`SimpleGraph.IsListColorable 3`): for every type of colours and every assignment of a finite list
of at least $3$ colours to each vertex, there is a proper colouring with each vertex coloured
from its list. This is `planarBipartiteThreeChoosable`, Erdős Problem 630.

## Sources

- T. F. Bloom, Erdős Problems, Problem 630, https://www.erdosproblems.com/630 (status PROVED (LEAN)); proved by N. Alon and M. Tarsi, Colorings and orientations of graphs, Combinatorica (1992), 125–134.
