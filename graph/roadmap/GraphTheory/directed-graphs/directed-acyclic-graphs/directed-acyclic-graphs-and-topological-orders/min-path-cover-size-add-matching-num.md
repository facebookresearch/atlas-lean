# Matching formula for vertex-disjoint path covers

Let `T` be a digraph on a finite
vertex type whose arcs are irreflexive and transitive (`IsTransitiveDAG T`). Then the least
number of vertex-disjoint paths covering all vertices (`minPathCoverSize T`) plus the matching
number of the bipartite double cover `doubleCover T` (two copies of the vertices, the left copy
of `a` joined to the right copy of `b` for each arc `a → b`) equals the number of vertices.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Methods, section "Proof of Dilworth's Theorem" (a maximal matching in the associated bipartite graph is equivalent to a minimal chain decomposition); D. R. Fulkerson, "Note on Dilworth's decomposition theorem for partially ordered sets", Proceedings of the American Mathematical Society 7 (1956), 701-702.
