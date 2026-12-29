# Partition Network eq

For a list of natural numbers $w_0,\ldots,w_{n-1}$, the partition network has $n+3$
vertices, source $1$, sink $2$ and required net flow $1$. Its edge records (endpoints, lower
bound, capacity) start with $(1,2,1,1)$. Next come $(0,j+3,w_j,w_j)$ in increasing order of
$j$ from $0$ to $n-1$, then $(1,j+3,w_j,w_j)$ in the same order. Both blocks are empty
when $n=0$.
