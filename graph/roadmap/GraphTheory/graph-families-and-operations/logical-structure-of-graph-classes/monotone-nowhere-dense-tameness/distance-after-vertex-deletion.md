# Distance between tuples after deleting a vertex set

Let $G$ be a simple undirected graph with vertex set $V$ and let $S\subseteq V$.
For vertices $x,y\in V$, let $d_S(x,y)$ be the minimum number of edges of a
path from $x$ to $y$ in the subgraph induced by $V\setminus S$. Set the distance
to $+\infty$ if there is no such path, in particular if either endpoint belongs
to $S$. For $x\notin S$ the path of length zero gives $d_S(x,x)=0$.

For tuples $\bar a,\bar b\in V^n$ of the same positive length $n$, put

$$
d_S(\bar a,\bar b)=\min_{1\le i,j\le n}d_S(a_i,b_j).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- K.-P. Podewski and M. Ziegler, [*Stable graphs*](https://doi.org/10.4064/fm-100-2-101-107), Fundamenta Mathematicae 100 (1978), 101–107, p. 102, path and distance conventions before Definition 1.
