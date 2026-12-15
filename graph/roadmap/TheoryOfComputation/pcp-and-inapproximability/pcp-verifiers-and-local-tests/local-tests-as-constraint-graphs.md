# Local tests as constraint graphs

Let $T$ be a local test on a finite set $P$ of proof positions, with a finite nonempty alphabet $\Gamma$, a finite nonempty seed set $R$ sampled uniformly, and a finite nonempty query index set $Q$. Its constraint graph $G_T$ has a vertex for every position (labelled in $\Gamma$) and a vertex for every random string $r$ (labelled in $\Gamma^Q$, the symbols $T$ is claimed to read on $r$); for every $r$ and $i \in Q$ there is an edge between $r$ and $\mathrm{query}(r,i)$ that is satisfied when the claimed tuple makes $D_r$ accept and its $i$-th entry equals the label of the position. Then $G_T$ is satisfiable iff some proof passes $T$ with probability $1$, and every labelling $\sigma$ violates at least a $\big(1 - \mathrm{acc}_T(\pi_\sigma)\big)/|Q|$ fraction of the edges, where $\pi_\sigma$ is the proof read off the position vertices. Hence $\mathrm{UNSAT}(G_T) \ge \big(1 - \max_\pi \mathrm{acc}_T(\pi)\big)/|Q|$. Here $\mathrm{UNSAT}(G_T)$ is the minimum fraction of violated edges over all labellings, and both this minimum and the maximum acceptance probability over proofs are attained.

## Sources

- S. Arora and B. Barak, "Computational Complexity: A Modern Approach", Cambridge University Press, 2009.
- I. Dinur, "The PCP Theorem by Gap Amplification", Journal of the ACM 54(3), 2007.
