# Minor maps

Let $H=(V',E')$ and $G=(V,E)$ be finite simple graphs. A *minor map* from $H$ to $G$ is a map $\mu:V'\to 2^V$ such that

1. each $\mu(n)$ is nonempty and induces a connected subgraph of $G$;
2. the sets $\mu(n)$ are pairwise disjoint; and
3. for every edge $\{n_1,n_2\}\in E'$, some edge of $G$ has one endpoint in $\mu(n_1)$ and the other in $\mu(n_2)$.

Thus a minor map is a branch-set model of $H$ in $G$.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, the definition of minor maps (p. 194).
- M. Grohe, "The complexity of homomorphism and constraint satisfaction problems seen from the other side", *Journal of the ACM* 54(1), Article 1, 2007; author's copy dated 8 September 2006, archived at <https://web.archive.org/web/20070621145327/http://www2.informatik.hu-berlin.de/~grohe/pub/gro07.pdf>, Section 2.3 (minor maps).
- Reinhard Diestel, *Graph Theory*, 6th ed., Section 1.7, pp. 19–20.
- S. Norin, *Graph Minor Theory*, lecture notes, McGill University, Winter 2017, [Section 1.1, p. 2](https://www.math.mcgill.ca/snorin/math599w2017/Notes.pdf#page=2), for branch-set models by vertex-disjoint connected subgraphs.
