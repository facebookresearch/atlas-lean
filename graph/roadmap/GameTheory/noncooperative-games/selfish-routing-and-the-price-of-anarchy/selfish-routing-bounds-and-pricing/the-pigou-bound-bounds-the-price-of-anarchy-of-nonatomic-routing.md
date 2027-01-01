# The Pigou bound bounds the price of anarchy of nonatomic routing

Let $\mathcal C$ be a class of continuous nondecreasing functions from $[0,\infty)$ to $[0,\infty)$.
Its [Pigou bound](pigou-bound-of-a-class-of-latency-functions.md) $\alpha(\mathcal C)$ is the supremum in $[0,\infty]$ of

$$
\frac{r\,c(r)}{x\,c(x)+(r-x)\,c(r)}
$$

over $c\in\mathcal C$ and all real $r,x\ge 0$, including $x>r$. A zero denominator gives ratio $1$, and the empty class has bound $0$.

Consider a [nonatomic routing instance](../routing-instance.md) with finite sets of edges, paths and commodities and decidable equality on edges and commodities. Each path serves one commodity and uses a set of edges. For each edge $e$, its latency $\ell_e:\mathbb R\to\mathbb R$ agrees on $[0,\infty)$ with some member of $\mathcal C$.

Let $f$ and $f^*$ be [feasible flows](../is-feasible.md) for the same demand: both assign nonnegative real amounts to paths and route the prescribed total for each commodity. For either flow $h$, write $h_e$ for the sum of the amounts on paths using $e$ and $C(h)=\sum_e \ell_e(h_e)\,h_e$ for its cost. A path's latency is the sum of its edge latencies at these loads.

If $f$ is a [Wardrop equilibrium](../is-wardrop.md), meaning that each path carrying positive flow has minimum latency among the paths of its commodity, then

$$
C(f) \le \alpha(\mathcal C)\, C(f^*).
$$

The comparison is in $[0,\infty]$, with $\infty\cdot 0=0$.

## Sources

- Tim Roughgarden, "The Price of Anarchy is Independent of the Network Topology", Journal of Computer and System Sciences, 2003.
- Jose R. Correa, Andreas S. Schulz and Nicolas E. Stier-Moses, "Selfish Routing in Capacitated Networks", Mathematics of Operations Research, 2004.
- Tim Roughgarden, "CS364A: Algorithmic Game Theory, Lecture Notes", Stanford University, Fall 2013, 2013.
