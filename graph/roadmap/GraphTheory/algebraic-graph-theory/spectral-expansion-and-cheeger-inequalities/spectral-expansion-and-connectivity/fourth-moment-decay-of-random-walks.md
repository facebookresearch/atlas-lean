# Fourth moments decay along expander walks

Let $G$ be a regular undirected multigraph with finite vertex set $V$ and finite edge-label set $L$.
Its rotation map is an involution of $V \times L$: the image $(w,j)$ of $(v,i)$ means that
label $i$ at $v$ leads to $w$ with reverse label $j$.
The [normalized walk](../../../graph-families-and-operations/expansion-and-mixing/expander-graph-operations/walk-operator.md)
$W$ averages the values at the neighbours of a vertex, counting one per label.
Write $\mathbb{E}_v$ for the uniform average over $V$. An empty average is zero, so $W=0$ in degree zero.

The [absolute spectral expansion](../../../graph-families-and-operations/expansion-and-mixing/expander-graph-operations/spectral-expansion.md)
$\lambda$ is the infimum of the numbers $c \ge 0$ such that
$\mathbb{E}_v (Wh)(v)^2 \le c^2 \mathbb{E}_v h(v)^2$ for every mean-zero $h : V \to \mathbb{R}$.

For every $f : V \to \mathbb{R}$, one step cannot increase the fourth moment:

$$\mathbb{E}_v (Wf)(v)^4 \le \mathbb{E}_v f(v)^4.$$

If $\mathbb{E}_v f(v) = 0$, then for all nonnegative integers $s,t$,
with $W^0$ the identity and $\lambda^0=1$ even when $\lambda=0$,

$$\mathbb{E}_v (W^{s+t} f)(v)^4 \le (\lambda^{4s} + \lambda^{2t})\, \mathbb{E}_v f(v)^4.$$

In particular,

$$\mathbb{E}_v (W^{2t} f)(v)^4 \le 2\lambda^{2t}\, \mathbb{E}_v f(v)^4.$$

## Sources

- S. Hoory, N. Linial, A. Wigderson, "Expander Graphs and Their Applications", Bulletin of the American Mathematical Society, 2006 (not read; unverified).
- S. P. Vadhan, "Pseudorandomness", Foundations and Trends in Theoretical Computer Science, 2012.
