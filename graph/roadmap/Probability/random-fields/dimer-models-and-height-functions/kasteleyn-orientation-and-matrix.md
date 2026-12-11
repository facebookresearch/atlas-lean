# Kasteleyn orientation and Kasteleyn matrix of a planar graph

A Kasteleyn orientation directs the edges of a finite planar simple graph so that every bounded face has an odd number of clockwise-oriented edges, yielding a skew-symmetric signed adjacency matrix whose Pfaffian encodes the dimer partition function.

Let $G = (V, E)$ be a finite connected planar simple graph embedded in $\mathbb{R}^2$ without edge crossings, with $|V| = 2n$ even ($n \ge 1$) and positive edge weights $\mathrm{wt} : E \to (0, \infty)$.

1. **Kasteleyn (clockwise-odd) orientation:** An orientation of $E$ is a **Kasteleyn orientation** if for every bounded face $f$ of the planar embedding, the number of boundary edges of $f$ directed clockwise around $f$ is odd.

2. **Skew-symmetric Kasteleyn matrix:** Given a Kasteleyn orientation on $G$, its **Kasteleyn matrix** $K = (K_{uv})_{u,v \in V}$ is the $2n \times 2n$ real skew-symmetric matrix ($K^\top = -K$) defined by

$$
K_{uv} := \begin{cases} \mathrm{wt}(uv) & \text{if } u \to v \text{ is a directed edge}, \\ -\mathrm{wt}(uv) & \text{if } v \to u \text{ is a directed edge}, \\ 0 & \text{otherwise.} \end{cases}
$$

3. **Complex Kasteleyn weighting on bipartite planar graphs:** When $G$ is planar, simple, and bipartite with bipartition $V = W \sqcup B$ ($|W| = |B| = n$), a unimodular complex weighting $\phi : E \to S^1 \subset \mathbb{C}$ defines the $n \times n$ white-to-black matrix $K_{W,B}(w, b) := \phi(wb)\,\mathrm{wt}(wb)$ (and the corresponding $2n \times 2n$ complex skew-symmetric matrix $K$ with $K_{wb} = K_{W,B}(w, b)$ and $K_{bw} = -K_{W,B}(w, b)$). The weighting $\phi$ satisfies the **bipartite Kasteleyn face condition** if around every bounded face of length $2k$ with consecutive vertices $w_1, b_1, \dots, w_k, b_k$, the alternating product of edge phases satisfies

$$
\prod_{j=1}^k \frac{\phi(w_j b_j)}{\phi(w_{j+1} b_j)} = (-1)^{k+1} \qquad (w_{k+1} := w_1).
$$

On a subgraph of $\mathbb{Z}^2$ all of whose bounded faces are unit squares (so $k = 2$ and $(-1)^{k+1} = -1$), for example the grid graph of a simply connected union of unit squares, weighting horizontal edges by $1$ and vertical edges by $i$ satisfies this condition: $\frac{1 \cdot 1}{i \cdot i} = -1$.

## Depends on

- [Dimer configuration and partition function on a finite weighted graph](dimer-configuration-and-partition-function.md)

## Proof depends on

- [Dimer configuration and partition function on a finite weighted graph](dimer-configuration-and-partition-function.md)

## Sources

- P. W. Kasteleyn, *Graph theory and crystal physics*, in *Graph Theory and Theoretical Physics*, Academic Press (1967), 43–110, Section 4.
- R. Kenyon, *Lectures on dimers*, in *Statistical Mechanics*, IAS/Park City Math. Ser. 16, Amer. Math. Soc. (2009), 191–230, [AMS](https://doi.org/10.1090/pcms/016/04), Section 3.
