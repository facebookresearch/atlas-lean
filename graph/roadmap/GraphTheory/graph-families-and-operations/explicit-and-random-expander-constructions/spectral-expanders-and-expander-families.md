# Spectral expanders and expander families

An $(n,d,\lambda)$-spectral expander is a connected graph on $n$ vertices of degree $d$ whose second-largest adjacency eigenvalue is at most $d(1-\lambda)$, and a $(d,\lambda)$-expander family is a sequence containing such a graph for each $n$ whose descriptions can be generated in time polynomial in $n$.

**Definition (Culf, Mastel, Paddock and Spirig).** Let $n$ and $d$ be non-negative integers and $\lambda$ a real number. A graph $G=(V,E)$ is an $(n,d,\lambda)$-spectral expander if $|V|=n$, the degree of $G$ is $d$, $G$ is connected, and the second-largest eigenvalue of the adjacency matrix $A(G)$ is at most $d(1-\lambda)$ (Definition 19).

A $(d,\lambda)$-expander family is a sequence of graphs $(G_n)$ such that $G_n$ is an $(n,d,\lambda)$-spectral expander for each $n$, and a description of $G_n$ can be generated in time polynomial in $n$ (Definition 19).

## Sources

- E. Culf, K. Mastel, C. Paddock and T. Spirig, "The quantum smooth label cover problem is undecidable", ICALP 2026, LIPIcs 374, article 71, doi:10.4230/LIPIcs.ICALP.2026.71: Definition 19 (p. 71:17).

## Related results

- [Explicit arithmetic constant-degree expanders on every number of vertices](arithmetic-expanders-on-every-vertex-count.md), which uses a different normalization of the spectral expansion parameter.
