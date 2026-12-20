# Reversing an odd-cone boundary ray gives an interior ray

Fix an integer $k\geq 3$ and let $\theta=2\pi/(2k+1)$. At each site use the same positive horizontal polar axis and the $2k+1$ sectors with boundary directions $j\theta$, for integers $0\leq j\leq 2k$, measured modulo $2\pi$. If $u$ and $v$ are distinct planar sites and the ray from $u$ through $v$ is a sector boundary at $u$, the ray from $v$ through $u$ is not a sector boundary at $v$.

## Depends on

- [Directed Yao graphs on planar points](../directed-yao-graph.md), for the common sector directions. No nearest-neighbor or pruning choice enters the statement.

## Proof depends on

The angular comparison uses the fact that $\pi$ is not an integer multiple of $\theta$ when the cone count is odd.

## Sources

- Y. Jin, J. Li and W. Zhan, [*Odd Yao-Yao Graphs are Not Spanners*](https://doi.org/10.4230/LIPIcs.SoCG.2018.49), SoCG 2018, §3.1, Definition 6 (p. 49:5) and Property 7 (p. 49:6).
