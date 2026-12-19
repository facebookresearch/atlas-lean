# Watts–Strogatz graph law

For $k\ge1$ and $n>2k$, start from the $2k$-regular ring. In
increasing order of clockwise offset and then of vertex, independently attempt to rewire each
slot with probability $p$. On an attempt choose uniformly among vertices other than the source
that are not adjacent to it before deletion. If there are none, or the coin fails, keep the old
edge. This gives a probability distribution on undirected simple graphs.

## Sources

- D. Watts and S. Strogatz, *Collective dynamics of small-world networks*, [Figure 1, p. 440](https://www.nature.com/articles/30918/figures/1), for the clockwise laps, uniform reconnection, and exclusion of duplicate edges. Their $k$ is total degree. The model here excludes the source itself as a new endpoint, tests eligibility before deletion and keeps the edge if there is no candidate; these are this definition's conventions, which the figure does not explicitly specify.
- [M. E. J. Newman, *Networks: An Introduction* (Section 15.1)](<https://doi.org/10.1093/acprof:oso/9780199206650.001.0001>) (not read; unverified), for the model.
