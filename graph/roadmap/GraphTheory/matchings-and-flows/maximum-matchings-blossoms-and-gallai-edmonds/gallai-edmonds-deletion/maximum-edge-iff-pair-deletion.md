# Which edges can be used by a maximum matching?

**Which edges can be used by a maximum matching?** An edge $uv$ occurs in some maximum
matching exactly when deleting both endpoints lowers the matching number by one. In
particular, every edge incident to a vertex of $D$ occurs in some maximum matching.

## Sources

- T. Tassa, *Finding All Maximally-Matchable Edges in a Bipartite Graph*, [Definition 1.1, p. 2, and Appendix A, p. 12](https://www.openu.ac.il/lists/mediaserver_documents/personalsites/tamirtassa/maxmatch.pdf#page=2), for maximally-matchable edges and disjoint extensions in bipartite graphs, and Proposition 2.4(2), p. 5, for edges at an uncovered vertex. Its §3, pp. 8–9, shows the forward direction of the endpoint-deletion test for bipartite graphs; the equivalence is not stated in the source and is proved here, without bipartiteness.
- For bipartite graphs, the $D$ case is Proposition 2.4(2) of the same paper: an edge at a vertex that some maximum matching leaves uncovered lies in some maximum matching. Here it is proved for every finite graph, by restricting a maximum matching that misses $u$ to the graph without $u$ and $v$, which loses at most its one edge at $v$.
