# Vertices of a configuration graph

Fix $k,n,s\in\mathbb N$, a set of tape symbols and a set of running states. The vertex set
consists of all [configurations](configuration.md) for $k$ work tapes and input length $n$
that [use at most $s$ cells](uses-at-most.md). That is, one interval per tape must cover
cell $0$, the head and all non-blank cells, with at most $s$ cells in total. There is no
reachability requirement. If $s<k$, the vertex set is empty.
