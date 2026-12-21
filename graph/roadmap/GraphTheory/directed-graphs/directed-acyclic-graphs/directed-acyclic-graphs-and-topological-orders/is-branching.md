# Branching of a digraph: a subdigraph with at most one outgoing arc per vertex

A branching
of a digraph `D` (Hujdurović, Husić, Milanič, Rizzi and Tomescu 2018, Definition 2.1, stated
there for an acyclic `D`) is a digraph `B` on the vertices of `D` whose
arcs are arcs of `D` (`B ≤ D`) and in which every vertex has at most one outgoing arc: if
`B.Adj u v` and `B.Adj u w` then `v = w`.
