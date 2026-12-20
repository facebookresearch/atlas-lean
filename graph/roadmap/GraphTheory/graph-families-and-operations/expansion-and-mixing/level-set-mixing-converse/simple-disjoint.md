# Disjoint-set inverse mixing for a regular simple graph

Let a finite nonempty undirected simple graph on $N$ vertices be $d$-regular with $d>0$
and decidable adjacency. Assume for all disjoint $S,T$ that the directed incidence count
from $S$ to $T$, divided by $d$, differs from $|S||T|/N$ by at most $θ\sqrt{|S||T|}$,
where $θ\ge0$. On real centered vectors the normalized walk has norm at most
$2(4θ+1/N)(1+\log N)$. The $1/N$ term bounds the diagonal of the centered loopless walk.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1, Theorem 4.16, p. 91, uses densities and disjoint sets and gives $O(θ\log(1/θ))$. The finite bound here has a dimension logarithm and a diagonal term; it is not a proof of that dimension-independent rate.
