# The greedy EASE ordering rule

Let $p$ be a natural number, let $V=\{0,\ldots,p-1\}$, and let $C=(C_{ji})_{j,i\in V}$ be a real matrix with rows and columns indexed by $V$, whose entry $C_{ji}$ is read **from** $j$ **into** $i$. For a set $U\subseteq V$ with at least two elements and a vertex $i\in U$, write

$$
M_i(U)=\max_{j\in U\setminus\{i\}}C_{ji}.
$$

Let $\pi$ be a permutation of $V$, read as sending each vertex to the position at which it is chosen. For each position $k\in\{0,\ldots,p-1\}$, let $U_k=\{v\in V:\pi(v)\ge k\}$ be the set of vertices not chosen before position $k$. Then $\pi$ is an output of the greedy ordering rule of extremal ancestral search (EASE) for $C$ when $p\ge2$ and, at every position $k$ at which $U_k$ has at least two elements, the vertex $\pi^{-1}(k)$ chosen at that position minimizes $M_i(U_k)$ over $i\in U_k$. A position at which a single vertex remains carries no condition.

## Sources

- N. Gnecco, N. Meinshausen, J. Peters, and S. Engelke, *Causal discovery in heavy-tailed models*, Ann. Statist. 49 (2021), 1755–1778, [doi:10.1214/20-AOS2021](https://doi.org/10.1214/20-AOS2021), §3.1 and Appendix B.4; locators checked in [arXiv:1908.05097v3](https://arxiv.org/abs/1908.05097v3).
