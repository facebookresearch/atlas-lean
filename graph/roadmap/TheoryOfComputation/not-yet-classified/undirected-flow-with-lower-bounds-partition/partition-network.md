# Partition Network

A list of $n$ natural numbers gives an undirected flow instance on vertices $0,\ldots,n+2$,
with source $1$, sink $2$ and required net flow $1$. The edge between $1$ and $2$ has lower
bound and capacity $1$. For each position $j$ (starting at $0$), the path from $0$ to $1$
through $j+3$ has both bounds on both edges equal to the entry at $j$. There are no other
edges. The empty list gives just the unit edge and an isolated vertex $0$.
