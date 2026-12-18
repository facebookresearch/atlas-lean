# Bar-Yossef–Birk–Jayram–Kol minrank characterization of linear index coding

For index coding with side information, the optimal length of a scalar binary linear index code equals the minrank of the side-information graph, and the optimal length of an arbitrary code lies between the maximum acyclic induced subgraph size and the minrank.

**Theorem (Bar-Yossef–Birk–Jayram–Kol, 2011).** An index coding instance on $n \ge 1$ receivers is a directed graph $G$ on $[n]$ without loops: receiver $i$ wants bit $x_i$ of $x \in \{0,1\}^n$ and knows $x_j$ for every out-neighbour $j$ of $i$ (an undirected graph is identified with the symmetric digraph having both arcs of each edge). A binary index code of length $\ell$ is a map $E : \{0,1\}^n \to \{0,1\}^\ell$ such that for each $i$ there is a decoder recovering $x_i$ from $E(x)$ and $(x_j)_{j \in N^+(i)}$ for all $x$; it is *linear* if $E$ is $\mathbb{F}_2$-linear. Define

$$
\operatorname{minrk}_2(G) = \min\{\operatorname{rank}_{\mathbb{F}_2}(A) : A \in \mathbb{F}_2^{n \times n},\ A_{ii} = 1,\ A_{ij} = 0 \text{ whenever } i \ne j \text{ and } (i, j) \notin E(G)\},
$$

and let $\mathrm{MAIS}(G)$ be the maximum number of vertices of an induced subgraph of $G$ that is acyclic (has no directed cycle). Then the minimum length of a linear index code for $G$ equals $\operatorname{minrk}_2(G)$, and the minimum length $\beta(G)$ of an arbitrary (possibly nonlinear) binary index code satisfies

$$
\mathrm{MAIS}(G) \le \beta(G) \le \operatorname{minrk}_2(G).
$$

Moreover $\beta(G) = \operatorname{minrk}_2(G)$ when $G$ is acyclic, when $G$ is an undirected perfect graph, and when $G$ is an undirected odd cycle (hole) of length at least $5$ or the complement of one (odd anti-hole).

## Expansion

A matrix $A$ fitting $G$ of rank $r$ yields a linear code: broadcast $Bx$ for a matrix $B$ whose rows form a basis of the row space of $A$; receiver $i$ computes $\langle A_i, x \rangle$ as a linear combination of the broadcast bits and subtracts the coordinates $A_{ij} x_j$ it knows, since $A_{ij} = 0$ outside its side information. Conversely, the decoding functionals of a linear code of length $\ell$, written in terms of $x$, form the rows of a matrix fitting $G$ whose row space lies in an $\ell$-dimensional space. For the lower bound, restricted to an acyclic induced subgraph the receivers can decode in reverse topological order, so the code determines all those bits and must have length at least $\mathrm{MAIS}(G)$. For perfect graphs $\mathrm{MAIS}$ equals the independence number and minrank is at most the clique cover number, which coincide; the odd hole and anti-hole cases are separate computations in the paper.

Key unstated prerequisites needed before this node is ready for formalization:

- Index coding with side-information digraphs and the decoding requirement.
- Matrices fitting a graph, their row spaces, and minrank over $\mathbb{F}_2$.
- Maximum acyclic induced subgraphs, perfect graphs and clique covers.

## Depends on

- [Linear code](../../error-correcting-codes/linear-codes/linear-code.md)

## Proof depends on

- [Linear code](../../error-correcting-codes/linear-codes/linear-code.md)
- [Haemers rank bound on Shannon capacity](../shannon-s-channel-coding-theorem/zero-error-compound-and-arbitrarily-varying/haemers-bound-shannon-capacity.md)

## Sources

- Z. Bar-Yossef, Y. Birk, T. S. Jayram and T. Kol, "Index coding with side information", *IEEE Transactions on Information Theory* 57(3) (2011), 1479–1494, [doi:10.1109/TIT.2010.2103753](https://doi.org/10.1109/TIT.2010.2103753) (the minrank characterization of linear codes, the lower bound by maximum acyclic induced subgraphs, and the equality cases for acyclic graphs, perfect graphs, odd holes and odd anti-holes).
