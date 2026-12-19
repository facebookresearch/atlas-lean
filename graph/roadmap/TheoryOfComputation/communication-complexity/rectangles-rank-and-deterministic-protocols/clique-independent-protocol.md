# An interactive protocol for clique versus independent set

In a finite simple undirected graph, Alice holds a clique and Bob a set containing no adjacent
vertices. Both know the graph and must output whether their sets intersect. If there are at
most $2^t$ vertices and a vertex or the no-offer symbol can be sent in $b$ bits (that is,
$|V|+1\le2^b$), a deterministic binary protocol computes the answer in depth at most
$t(2b+1)+2$. Empty sets and the empty graph are allowed. Each halving stage uses at most
two vertex offers and one membership bit; the bound counts all bits from both parties.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). T. Roughgarden, [*Communication Complexity (for Algorithm Designers)*](https://arxiv.org/abs/1509.06257v1), September 2015, §4.2.2, pp. 51–53, gives the halving protocol with communication of order log squared in the number of vertices. The exact depth bound with fixed-width messages and the degenerate cases are proved here.
