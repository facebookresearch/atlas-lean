# Graph energy

The energy of a finite simple graph is the sum of the absolute values of the eigenvalues of its adjacency matrix.

Let $G$ be a finite simple graph with $n\ge1$ vertices and adjacency matrix $A$, the symmetric $0/1$ matrix with $A_{uv}=1$ exactly when the vertices $u$ and $v$ are adjacent. Since $A$ is real symmetric, its eigenvalues $\lambda_1,\dots,\lambda_n$, listed with multiplicity, are real. The energy of $G$ is

$$E(G)=\sum_{i=1}^{n}|\lambda_i|.$$

It does not depend on the labelling of the vertices. The edgeless graph has $E(G)=0$, and $E(K_2)=2$.

## Context

Graduate spectral graph theory and chemical graph theory. In Hückel theory the total $\pi$-electron energy of a conjugated hydrocarbon whose bonding levels are doubly occupied and whose antibonding levels are empty is $n\alpha+\beta E(G)$; Gutman proposed studying $E(G)$ as an invariant of arbitrary graphs.

## Depends on

None.

## Proof depends on

None.

## Sources

- Ivan Gutman, *The energy of a graph*, Berichte der Mathematisch-Statistischen Sektion im Forschungszentrum Graz 103 (1978) 1–22.
- Xueliang Li, Yongtang Shi and Ivan Gutman, *Graph Energy*, Springer, 2012, Ch. 1, Sect. 1.1, Eq. (1.2). <https://doi.org/10.1007/978-1-4614-4220-2>
