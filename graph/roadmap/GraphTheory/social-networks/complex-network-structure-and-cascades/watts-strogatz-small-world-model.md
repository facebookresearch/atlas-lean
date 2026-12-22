# Watts–Strogatz graph law

Let $k\ge1$ and $n>2k$, and let $p\in[0,1]$. The vertices are
the residues $0,\dots,n-1$ modulo $n$. Start from the $2k$-regular ring lattice, in which distinct
vertices are adjacent when they differ by $1,\dots,k$ modulo $n$. Its $nk$ edges are the clockwise
slots $(i,r)$, one for each vertex $i$ and each offset $1\le r\le k$: slot $(i,r)$ joins its fixed
source $i$ to its target, initially $i+r$ modulo $n$. In increasing order of $r$ and then of $i$,
independently attempt to rewire each slot with probability $p$. On an attempt choose uniformly
among vertices other than the source that are not adjacent to it before deletion, and make that
vertex the slot's new target. If there are none, or the coin fails, keep the old edge. The
outcome is the simple graph whose edges join each slot's source to its target. This gives a
probability distribution on undirected simple graphs.

## Sources

- D. Watts and S. Strogatz, *Collective dynamics of small-world networks*, [Figure 1, p. 440](https://www.nature.com/articles/30918/figures/1), for the clockwise laps, uniform reconnection, and exclusion of duplicate edges. Their $k$ is total degree. The model here excludes the source itself as a new endpoint, tests eligibility before deletion and keeps the edge if there is no candidate; these are this definition's conventions, which the figure does not explicitly specify.
- [M. E. J. Newman, *Networks: An Introduction* (Section 15.1)](<https://doi.org/10.1093/acprof:oso/9780199206650.001.0001>) (not read; unverified), for the model.
