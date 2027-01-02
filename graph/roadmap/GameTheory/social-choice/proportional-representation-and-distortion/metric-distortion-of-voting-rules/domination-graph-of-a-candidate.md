# Domination graph of a candidate

Let $C$ be a finite nonempty set of candidates and $V$ any set of voters, possibly empty.
A ranking profile $\sigma$ assigns each voter $v$ a strict total order $\succ_v$ on $C$.
Write $\mathrm{top}(v)$ for the candidate that $v$ ranks first.

For $a \in C$, the domination graph $G_\sigma(a)$ is the bipartite graph on two copies of $V$.
A voter $v$ on the left is adjacent to a voter $v'$ on the right if and only if $v$ ranks $a$
at least as high as $\mathrm{top}(v')$, that is, $a = \mathrm{top}(v')$ or
$a \succ_v \mathrm{top}(v')$. No edge joins two vertices on the same side.

## Sources

- V. Gkatzelis, D. Halpern, N. Shah, "Resolving the Optimal Metric Distortion Conjecture", FOCS 2020, arXiv:2004.07447.
