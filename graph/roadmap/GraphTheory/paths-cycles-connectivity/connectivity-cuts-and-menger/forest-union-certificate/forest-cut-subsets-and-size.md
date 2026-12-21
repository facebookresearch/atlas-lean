# Cut characterization and size of a labelled forest

In a finite undirected multigraph
with $n\ge1$ vertices, an edge set $A$ is a forest exactly when every subset of $A$ is a cut
of the spanning restriction to $A$. Equivalently, it suffices to check the singleton cuts,
i.e. that all edges of $A$ are bridges there. Such a forest has at most $n-1$ edges.

## Sources

- G. Bezdrighin et al., *Deterministic Distributed Sparse and Ultra-Sparse Spanners and Connectivity Certificates*, [Appendix G, p. 29](https://arxiv.org/pdf/2204.14086v2#page=29), for the forest size estimate in the certificate argument. The subset-cut characterization is proved here for edge-labelled multigraphs.
